module

public import MobilityMatters.Survey.Scattering.NoSolver
public import MobilityMatters.Survey.Scattering.Models.WeakMultiplicity
public import MobilityMatters.Survey.Scattering.Models.Assumptions.WeakMultiplicity

@[expose] public section

/-!
# Scattering, `weak-multiplicity`: the outstanding rows, refuted at the model (hub task 956)

The rows of the variant `weak_multiplicity` of the family `scattering` that hub task 956
asked for, read at the generated model. Since 25 Dec 2026 the rows are bound to the coin model
`Survey/Scattering/WeakMultiplicityCoinModel.lean`, where they are proved.
**The two rows are false at the variant's generated model `model_weak_multiplicity`**.
This file records the two refutations, with their witness.

| row | source | status at `model_weak_multiplicity` | Lean name |
|---|---|---|---|
| `obligation_Bramas2017RandomBit_weak_multiplicity_0` | [Bramas2017RandomBit] Thm 4.2 p.16 with `f = log ∘ log` (p.18), Cor 4.1 p.19: `SA_{log∘log}` scatters in `O(log log n)` expected rounds | REFUTED WITH A WITNESS (model shape: no coins) | `not_obligation_Bramas2017RandomBit_weak_multiplicity_0_at_generated_model` |
| `obligation_optimal_colours_weak_multiplicity` | survey optimality, `0` colours | REFUTED WITH A WITNESS (model shape; its upper half is a claim) | `not_obligation_optimal_colours_weak_multiplicity_at_generated_model` |
| `obligation_optimal_time_weak_multiplicity` | survey optimality, `Θ(log log n)` among bit-optimal algorithms ([Bramas2017RandomBit] Thm 4.5 p.18) | NOT STATED HERE: this model counts no random bits; on the coin model the row is proved for `BitOptimal` (`WeakMultiplicityCoinBits.lean`). Its shape refutation for every class is `Proofs.not_obligation_optimal_time_weak_multiplicity_shape` | — |

**The witness.**  `every_program_fails_at_model`: for every program `u` of the model there is
an instance that the model admits for `u` and that `u` does not solve. That instance is the
start with every robot of a team `k ≥ 2` on one point. In the admitted FSYNC run (a legal SSYNC
schedule) the adversary gives every robot the same frame, and the robots never stand on
distinct points (`Proofs.colocated_unsolvable`, `Proofs.no_solverT`; [Dieudonne2009Scatter]
§3.1, Lemma 1 p.3). Each row is an upper bound on the class of all admitted teams (`ClaimT …
Bound.finite …`, or a colour complexity whose upper half is such a claim), so the witness
refutes it.

**Why this does not refute the paper.**  The engine has no coins. The robots of the model
are oblivious (`axes_weak_multiplicity.memory = .oblivious`), and the state of an oblivious
robot is `Unit`, so the axis value `algorithm = randomized` gives the program no random bits.
The generated model is, in effect, the deterministic model of the variant, where scattering is
impossible. The refutations are **model-fidelity flags, not results** (as for hub task 955):
the source's theorems (expected rounds, random-bit optimality) are stated on the coin model
instead. The refutations repeat the `_shape` theorems of
`Survey/Scattering/Proofs.lean`, stated here in their bound forms.

All the declarations depend only on `propext`, `Classical.choice` and `Quot.sound`.

[Bramas2017RandomBit]: Bramas, Tixeuil, "Random bit complexity of mobile robots scattering"
Since 3 Dec 2026 (hub task 1807) the file imports the generic impossibility
(`Survey/Scattering/NoSolver.lean`) instead of `Proofs.lean`, and proves each refutation from
its generic shape, specialised to the variant's model.

[Dieudonne2009Scatter]: https://arxiv.org/abs/cs/0701179
-/

namespace MobilityMatters.Survey.Scattering.Rows.WeakMultiplicityRemaining

open MobilityMatters.Formalization
open MobilityMatters.Survey.Scattering.Models
open MobilityMatters.Survey.Scattering.Proofs

/-- **The witness**: every program of `model_weak_multiplicity` has an instance that the model
admits for it and that it does not solve (the co-located start, with identical frames). -/
theorem every_program_fails_at_model (u : model_weak_multiplicity.Algo) :
    ∃ w, model_weak_multiplicity.admits u w ∧ ¬ model_weak_multiplicity.Solves u w :=
  no_solverT axes_weak_multiplicity goal_weak_multiplicity ⟨rfl, rfl⟩ rfl rfl rfl (by decide) rfl
    (fun V h => by simp [goal_weak_multiplicity] at h) u

/-- Row `obligation_Bramas2017RandomBit_weak_multiplicity_0`: **refuted** at the variant's
model (model shape: no coins; witness `every_program_fails_at_model`). -/
theorem not_obligation_Bramas2017RandomBit_weak_multiplicity_0_at_generated_model :
    ¬ Claims.scattering.obligation_Bramas2017RandomBit_weak_multiplicity_0
      model_weak_multiplicity model_weak_multiplicity_assumptions :=
  not_claimT axes_weak_multiplicity goal_weak_multiplicity ⟨rfl, rfl⟩ rfl rfl rfl (by decide) rfl
    (fun V h => by simp [goal_weak_multiplicity] at h) _ _ _

/-- Row `obligation_optimal_colours_weak_multiplicity`: **refuted** at the variant's model (its
upper half is a claim on every team; model shape: no coins). -/
theorem not_obligation_optimal_colours_weak_multiplicity_at_generated_model :
    ¬ Claims.scattering.obligation_optimal_colours_weak_multiplicity
      model_weak_multiplicity model_weak_multiplicity_assumptions :=
  not_colourComplexityT axes_weak_multiplicity goal_weak_multiplicity ⟨rfl, rfl⟩ rfl rfl rfl (by decide) rfl
    (fun V h => by simp [goal_weak_multiplicity] at h) _

end MobilityMatters.Survey.Scattering.Rows.WeakMultiplicityRemaining
