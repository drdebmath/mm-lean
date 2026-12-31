module

public import MobilityMatters.Survey.Scattering.NoSolver
public import MobilityMatters.Survey.Scattering.Models.AsyncRigidBlind
public import MobilityMatters.Survey.Scattering.Models.Assumptions.AsyncRigidBlind

@[expose] public section

/-!
# Scattering, `async-rigid-blind`: the outstanding rows, refuted at the model (hub task 958)

The two rows of the variant `async_rigid_blind` of the family `scattering` that hub task 958
asked for, read at the generated model. Since 25 Dec 2026 the rows are bound to the coin model
`Survey/Scattering/AsyncRigidBlindCoinModel.lean`, where they are proved.
**Both rows are false at the variant's generated model `model_async_rigid_blind`**. This file
records the two refutations, with their witness.

| row | source | status at `model_async_rigid_blind` | Lean name |
|---|---|---|---|
| `obligation_Lechine2019Asynchronous_async_rigid_blind_0` | [Lechine2019Asynchronous] §4, Algorithm 1 and Theorem 2 p.9 (blind robots with weak local multiplicity detection, rigid moves, ASYNC, in `ℝ²`: scattering with probability 1 from any start; Lemma 3, success probability `≥ 2^{-2n}` per attempt) | REFUTED WITH A WITNESS (model shape: no coins) | `not_obligation_Lechine2019Asynchronous_async_rigid_blind_0_at_generated_model` |
| `obligation_optimal_colours_async_rigid_blind` | survey optimality, `0` colours | REFUTED WITH A WITNESS (model shape; its upper half is a claim) | `not_obligation_optimal_colours_async_rigid_blind_at_generated_model` |

**The witness.**  `every_program_fails_at_model`: for every program `u` of the model there is
an instance that the model admits for `u` and that `u` does not solve. That instance is the
start with every robot of a team `k ≥ 2` on one point. In the admitted synchronous run (the
trace of a fair asynchronous execution) the adversary gives every robot the same frame, and
the robots never stand on distinct points (`Proofs.colocated_unsolvable`, `Proofs.no_solverT`:
[Dieudonne2009Scatter] §3.1, Lemma 1 p.3, with the paper's own adversary). Each row is an upper
bound on the class of all admitted teams (`ClaimT … Bound.finite …`, or a colour complexity
whose upper half is such a claim), so the witness refutes it.

**Why this does not refute the paper.**  The engine has no coins. The robots of the model are
oblivious, and the state of an oblivious robot is `Unit` (`planeState .oblivious`), so the axis
value `algorithm = randomized` gives the program no random bits. The generated model is, in
effect, the deterministic model of the variant, where the co-located start cannot be split.
Algorithm 1 of [Lechine2019Asynchronous] breaks the symmetry with random bits (a random
destination `u(i)`), which the model cannot express. The refutations are **model-fidelity
flags, not results**: the source's randomized theorem (probability 1, expected time) cannot
be stated on this model. It is proved on the coin model, to which the rows are bound since 25 Dec
2026 (`Survey/Scattering/AsyncRigidBlindCoins.lean`, hub task 7065). The refutations repeat the
`_shape` theorems of `Survey/Scattering/Proofs.lean`, stated here in their bound forms.

All the declarations depend only on `propext`, `Classical.choice` and `Quot.sound`.

[Lechine2019Asynchronous]: https://arxiv.org/abs/1905.09177
Since 3 Dec 2026 (hub task 1807) the file imports the generic impossibility
(`Survey/Scattering/NoSolver.lean`) instead of `Proofs.lean`, and proves each refutation from
its generic shape, specialised to the variant's model.

[Dieudonne2009Scatter]: https://arxiv.org/abs/cs/0701179
-/

namespace MobilityMatters.Survey.Scattering.Rows.AsyncRigidBlindRemaining

open MobilityMatters.Formalization
open MobilityMatters.Survey.Scattering.Models
open MobilityMatters.Survey.Scattering.Proofs

/-- **The witness**: every program of `model_async_rigid_blind` has an instance that the model
admits for it and that it does not solve (the co-located start, with identical frames). -/
theorem every_program_fails_at_model (u : model_async_rigid_blind.Algo) :
    ∃ w, model_async_rigid_blind.admits u w ∧ ¬ model_async_rigid_blind.Solves u w :=
  no_solverT axes_async_rigid_blind goal_async_rigid_blind ⟨rfl, rfl⟩ rfl rfl rfl (by decide) rfl
    (fun V h => by simp [goal_async_rigid_blind] at h) u

/-- Row `obligation_Lechine2019Asynchronous_async_rigid_blind_0`: **refuted** at the variant's
model (model shape: no coins; witness `every_program_fails_at_model`). -/
theorem not_obligation_Lechine2019Asynchronous_async_rigid_blind_0_at_generated_model :
    ¬ Claims.scattering.obligation_Lechine2019Asynchronous_async_rigid_blind_0
      model_async_rigid_blind model_async_rigid_blind_assumptions :=
  not_claimT axes_async_rigid_blind goal_async_rigid_blind ⟨rfl, rfl⟩ rfl rfl rfl (by decide) rfl
    (fun V h => by simp [goal_async_rigid_blind] at h) _ _ _

/-- Row `obligation_optimal_colours_async_rigid_blind`: **refuted** at the variant's model (its
upper half is a claim on every team; model shape: no coins). -/
theorem not_obligation_optimal_colours_async_rigid_blind_at_generated_model :
    ¬ Claims.scattering.obligation_optimal_colours_async_rigid_blind
      model_async_rigid_blind model_async_rigid_blind_assumptions :=
  not_colourComplexityT axes_async_rigid_blind goal_async_rigid_blind ⟨rfl, rfl⟩ rfl rfl rfl (by decide) rfl
    (fun V h => by simp [goal_async_rigid_blind] at h) _

end MobilityMatters.Survey.Scattering.Rows.AsyncRigidBlindRemaining
