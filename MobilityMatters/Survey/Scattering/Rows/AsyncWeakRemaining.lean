module

public import MobilityMatters.Survey.Scattering.NoSolver
public import MobilityMatters.Survey.Scattering.Models.AsyncWeak
public import MobilityMatters.Survey.Scattering.Models.Assumptions.AsyncWeak

@[expose] public section

/-!
# Scattering, `async-weak`: the outstanding rows, refuted at the model (hub task 957)

The rows of the variant `async_weak` of the family `scattering` that hub task 957 asked for,
read at the generated model. Since 25 Dec 2026 the rows are bound to the coin model
`Survey/Scattering/AsyncWeakCoinModel.lean`, where they are proved. **Both rows are false at the variant's generated model
`model_async_weak`**. This file records the two refutations, with their witness.

| row | source | status at `model_async_weak` | Lean name |
|---|---|---|---|
| `obligation_Lechine2019Asynchronous_async_weak_0` | [Lechine2019Asynchronous] Theorem 4 (PDF p.13), Algorithm 3 (p.13): "Algorithm 3 solves the flexible ASYNC scattering problem in R2" (randomized, oblivious, weak multiplicity detection, non-rigid moves, any `n`, any start; scattering with probability 1) | REFUTED WITH A WITNESS (model shape: no coins) | `not_obligation_Lechine2019Asynchronous_async_weak_0_at_generated_model` |
| `obligation_optimal_colours_async_weak` | survey optimality, `0` colours | REFUTED WITH A WITNESS (model shape; its upper half is a claim) | `not_obligation_optimal_colours_async_weak_at_generated_model` |

**The witness.**  `every_program_fails_at_model`: for every program `u` of the model there is an
instance that the model admits for `u` and that `u` does not solve. That instance is the start
with every robot of a team `k ≥ 2` on one point. In the admitted FSYNC run (the trace of a fair
asynchronous execution) the adversary gives every robot the same frame, and the robots never
stand on distinct points (`Proofs.colocated_unsolvable`, `Proofs.no_solverT`;
[Dieudonne2009Scatter] §3.1, Lemma 1 p.3). Each row is an upper bound on the class of all
admitted teams (`ClaimT …  Bound.finite …`, or a colour complexity whose upper half is such a
claim), so the witness refutes it.

**Why this does not refute the paper.**  The engine has no coins. The robots of the model are
oblivious (`axes_async_weak.memory = .oblivious`), and the state of an oblivious robot is `Unit`,
so the axis value `algorithm = randomized` gives the program no random bits. The generated model
is, in effect, the deterministic model of the variant, where scattering is impossible. The
refutations are **model-fidelity flags, not results** (as for hub tasks 955 and 956): the
source's theorem (scattering with probability 1 by random directions) cannot be stated on this
model. The rows are proved on the coin model by another algorithm
(`Survey/Scattering/AsyncWeakDense.lean`, hub task 7070). The refutations repeat the `_shape` theorems of
`Survey/Scattering/Proofs.lean`, stated here in their bound forms.

All the declarations depend only on `propext`, `Classical.choice` and `Quot.sound`.

[Lechine2019Asynchronous]: Lechine, Tixeuil et al., "Asynchronous scattering"
Since 3 Dec 2026 (hub task 1807) the file imports the generic impossibility
(`Survey/Scattering/NoSolver.lean`) instead of `Proofs.lean`, and proves each refutation from
its generic shape, specialised to the variant's model.

[Dieudonne2009Scatter]: https://arxiv.org/abs/cs/0701179
-/

namespace MobilityMatters.Survey.Scattering.Rows.AsyncWeakRemaining

open MobilityMatters.Formalization
open MobilityMatters.Survey.Scattering.Models
open MobilityMatters.Survey.Scattering.Proofs

/-- **The witness**: every program of `model_async_weak` has an instance that the model admits
for it and that it does not solve (the co-located start, with identical frames). -/
theorem every_program_fails_at_model (u : model_async_weak.Algo) :
    ∃ w, model_async_weak.admits u w ∧ ¬ model_async_weak.Solves u w :=
  no_solverT axes_async_weak goal_async_weak ⟨rfl, rfl⟩ rfl rfl rfl (by decide) rfl
    (fun V h => by simp [goal_async_weak] at h) u

/-- Row `obligation_Lechine2019Asynchronous_async_weak_0`: **refuted** at the variant's model
(model shape: no coins; witness `every_program_fails_at_model`). -/
theorem not_obligation_Lechine2019Asynchronous_async_weak_0_at_generated_model :
    ¬ Claims.scattering.obligation_Lechine2019Asynchronous_async_weak_0
      model_async_weak model_async_weak_assumptions :=
  not_claimT axes_async_weak goal_async_weak ⟨rfl, rfl⟩ rfl rfl rfl (by decide) rfl
    (fun V h => by simp [goal_async_weak] at h) _ _ _

/-- Row `obligation_optimal_colours_async_weak`: **refuted** at the variant's model (its upper
half is a claim on every team; model shape: no coins). -/
theorem not_obligation_optimal_colours_async_weak_at_generated_model :
    ¬ Claims.scattering.obligation_optimal_colours_async_weak
      model_async_weak model_async_weak_assumptions :=
  not_colourComplexityT axes_async_weak goal_async_weak ⟨rfl, rfl⟩ rfl rfl rfl (by decide) rfl
    (fun V h => by simp [goal_async_weak] at h) _

end MobilityMatters.Survey.Scattering.Rows.AsyncWeakRemaining
