module

public import MobilityMatters.Survey.Scattering.NoSolver
public import MobilityMatters.Survey.Scattering.Models.SsyncRandomized
public import MobilityMatters.Formalization.Bound.Scattering.SsyncRandomized

@[expose] public section

/-!
# Scattering, `ssync-randomized`: the outstanding rows, refuted at the model (hub task 955)

The four rows of the variant `ssync_randomized` of the family `scattering` that hub task 955
asked for, stated through their bound statements
(`Formalization/Bound/Scattering/SsyncRandomized.lean`, ledger `Formalization/Bindings.json`).
**Each row is false at the variant's generated model `model_ssync_randomized`**. This file
records the four refutations, each with its witness.

**8 Dec 2026 (hub task #392, generator 2b).** The rows `obligation_Dieudonne2009Scatter_ssync_randomized_0`
and `obligation_optimal_colours_ssync_randomized` are now stated on the coin runs against an adaptive
adversary (`Assemble/Plane/ProbabilisticGoal.lean`, `CoinRuns.SolvesAS`; STATED ONLY). Their two
refutations here keep the historical reading, written out (`ClaimT …`, `ColourComplexityIsT …` over
`model_ssync_randomized`); they no longer refute the rows. The other two rows are unchanged (the
Clement bound waits for the survey-data decision).

| row | source | status at `model_ssync_randomized` | Lean name |
|---|---|---|---|
| `obligation_Dieudonne2009Scatter_ssync_randomized_0` | [Dieudonne2009Scatter] Thm 5 p.5 (Procedure SP scatters in SSM with probability 1) | REFUTED WITH A WITNESS (model shape: no coins) | `not_obligation_Dieudonne2009Scatter_ssync_randomized_0_at_model` |
| `obligation_Clement2010Cost_ssync_randomized_1` | [Clement2010Cost] (Lemma 4 states `O(n)` expected rounds for scattering, not the survey's `O(1)`) | REFUTED WITH A WITNESS (model shape) | `not_obligation_Clement2010Cost_ssync_randomized_1_at_model` |
| `obligation_optimal_colours_ssync_randomized` | survey optimality, `0` colours | REFUTED WITH A WITNESS (model shape; its upper half is a claim) | `not_obligation_optimal_colours_ssync_randomized_at_model` |
| `obligation_optimal_time_ssync_randomized` (`_upper`, repair 6) | survey optimality, `O(1)` expected rounds, upper half | REFUTED WITH A WITNESS (model shape) | `not_obligation_optimal_time_ssync_randomized_upper_at_model` |

**The witness.**  `every_program_fails_at_model`: for every program `u` of the model there is
an instance that the model admits for `u` and that `u` does not solve. That instance is the
start with every robot of a team `k ≥ 2` on one point. In the admitted FSYNC run (a legal SSYNC
schedule) the adversary gives every robot the same frame, and the robots never stand on
distinct points (`Proofs.colocated_unsolvable`, `Proofs.no_solverT`: [Dieudonne2009Scatter]
§3.1, Lemma 1 p.3, with the paper's own adversary). Each row is an upper bound on the class of
all admitted teams (`ClaimT … Bound.finite …`, or a colour complexity whose upper half is
such a claim), so the witness refutes it.

**Why this does not refute the papers.**  The engine has no coins. The robots of the model
are oblivious, and the state of an oblivious robot is `Unit` (`planeState .oblivious`), so the
axis value `algorithm = randomized` (`Assumptions/Model/Algorithm/Randomized.lean`, `holds :=
fun _ => True`) gives the program no random bits. The generated model is, in effect, the
deterministic model of the variant, where [Dieudonne2009Scatter] Lemma 1 rules scattering out.
The refutations are **model-fidelity flags, not results**: the sources' randomized theorems
(probability 1 and expected time) cannot be stated until there is a randomized engine. The
refutations repeat the `_shape` theorems of `Survey/Scattering/Proofs.lean`, stated here in
their bound forms.

All the declarations depend only on `propext`, `Classical.choice` and `Quot.sound`.

Since 3 Dec 2026 (hub task 1807) the file imports the generic impossibility
(`Survey/Scattering/NoSolver.lean`) instead of `Proofs.lean`, and proves each refutation from
its generic shape, specialised to the variant's model.

[Dieudonne2009Scatter]: https://arxiv.org/abs/cs/0701179
-/

namespace MobilityMatters.Survey.Scattering.Rows.SsyncRandomizedRemaining

open MobilityMatters.Formalization
open MobilityMatters.Survey.Scattering.Models
open MobilityMatters.Survey.Scattering.Proofs

/-- **The witness**: every program of `model_ssync_randomized` has an instance that the model
admits for it and that it does not solve (the co-located start, with identical frames). -/
theorem every_program_fails_at_model (u : model_ssync_randomized.Algo) :
    ∃ w, model_ssync_randomized.admits u w ∧ ¬ model_ssync_randomized.Solves u w :=
  no_solverT axes_ssync_randomized goal_ssync_randomized ⟨rfl, rfl⟩ rfl rfl rfl (by decide) rfl
    (fun V h => by simp [goal_ssync_randomized] at h) u

/-- Row `obligation_Dieudonne2009Scatter_ssync_randomized_0`, **historical reading** (the `ClaimT`
over the generated model, before hub task #392 restated the row on the coin runs): **refuted** at the
variant's model (model shape: no coins; witness `every_program_fails_at_model`). -/
theorem not_obligation_Dieudonne2009Scatter_ssync_randomized_0_at_model :
    ¬ ClaimT model_ssync_randomized Bound.finite (Bound.atMost (fun _ => 0)) (Bound.finite)
      (Bound.finite) :=
  not_claimT axes_ssync_randomized goal_ssync_randomized ⟨rfl, rfl⟩ rfl rfl rfl (by decide) rfl
    (fun V h => by simp [goal_ssync_randomized] at h) _ _ _

/-- Row `obligation_Clement2010Cost_ssync_randomized_1`: **refuted** at the variant's model
(model shape: no coins; witness `every_program_fails_at_model`). -/
theorem not_obligation_Clement2010Cost_ssync_randomized_1_at_model :
    ¬ Claims.scattering.obligation_Clement2010Cost_ssync_randomized_1_at_model :=
  not_claimT axes_ssync_randomized goal_ssync_randomized ⟨rfl, rfl⟩ rfl rfl rfl (by decide) rfl
    (fun V h => by simp [goal_ssync_randomized] at h) _ _ _

/-- Row `obligation_optimal_colours_ssync_randomized`, **historical reading** (the
`ColourComplexityIsT` over the generated model, before hub task #392): **refuted** at the variant's
model (its upper half is a claim on every team; model shape: no coins). -/
theorem not_obligation_optimal_colours_ssync_randomized_at_model :
    ¬ ColourComplexityIsT model_ssync_randomized 0 Bound.finite :=
  not_colourComplexityT axes_ssync_randomized goal_ssync_randomized ⟨rfl, rfl⟩ rfl rfl rfl (by decide) rfl
    (fun V h => by simp [goal_ssync_randomized] at h) _

/-- Row `obligation_optimal_time_ssync_randomized` (stated as its upper half
`obligation_optimal_time_ssync_randomized_upper`, repair 6): **refuted** at the variant's model
(model shape: no coins). -/
theorem not_obligation_optimal_time_ssync_randomized_upper_at_model :
    ¬ Claims.scattering.obligation_optimal_time_ssync_randomized_upper_at_model :=
  not_claimT axes_ssync_randomized goal_ssync_randomized ⟨rfl, rfl⟩ rfl rfl rfl (by decide) rfl
    (fun V h => by simp [goal_ssync_randomized] at h) _ _ _

end MobilityMatters.Survey.Scattering.Rows.SsyncRandomizedRemaining

