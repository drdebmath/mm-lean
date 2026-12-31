module

public import MobilityMatters.Survey.UniformDeploymentMyopic.Models.ExplicitTermination

@[expose] public section

/-!
# The rows of `uniform-deployment-myopic/explicit_termination` at the variant's model

Hub task #6103.  Source: [Shibata2026Myopic] (SIROCCO 2026, LNCS 16488), Theorem 3, p. 514 (the
paper gives only an outline of the proof).  The model, and the full proof of Theorem 3 along that
outline (`Models.ExplicitTermination.no_algorithm`), are those of hub task #837, on the source
contract #893.  This file adds no new proof of Theorem 3: it states the rows in the bound form
and records that they are not vacuous.

| source | Lean | status |
|---|---|---|
| Theorem 3, p. 514 (row `lb_Shibata2026Myopic_explicit_termination_0`) | `obligation_lb_Shibata2026Myopic_explicit_termination_0_at_model` | PROVED |
| Theorem 3, p. 514, any number of colours (row `optimal_colours`) | `obligation_optimal_colours_explicit_termination_at_model` | PROVED |
| Theorem 3, p. 514, any visibility (row `optimal_visibility`) | `obligation_optimal_visibility_explicit_termination_at_model` | PROVED |
| Theorem 3 on the instances of its outline (`k` divides `n`), any colour type, any visibility | `no_algorithm_divisible` | PROVED |
| Definition 1, p. 513, can be met on an instance of that class | `goal_met_divisible` | PROVED (sanity) |

## Declared deviations

* **Bound statements.**  The generator has written no file
  `Formalization/Bound/UniformDeploymentMyopic/ExplicitTermination.lean`, because the model of this
  variant is hand-written (`Bindings.json` says "no model").  Each theorem below is stated as the
  row's obligation at `model_explicit_termination`, the statement a bound row `<row>_at_model`
  abbreviates.  The rows read no class of instances or programs, so no `_at_model_inhabited` or
  `_at_model_programs_met` statement belongs to them.
* **One proposition, three rows.**  The survey records all three measures as impossible, so the
  three obligations are the same proposition `Question M finite finite finite finite`.  It reads
  none of the model's measures, which are placeholders there.
* **Colours.**  The palette of the model is `ℕ`; `no_algorithm_divisible` holds for every type of
  colours.
* **Instances.**  The failing instances here are two robots on two nodes, or `m` robots on `3m`
  nodes, so the common gap of the paper's first run is `1`.
-/

namespace MobilityMatters.Survey.UniformDeploymentMyopic.RowsExplicitTermination

open MobilityMatters.Formalization
open MobilityMatters.Survey.UniformDeploymentMyopic.Models.ExplicitTermination

universe u

/-- **[Shibata2026Myopic], Theorem 3, p. 514**: no algorithm reaches uniform deployment with
explicit termination, at the variant's model. -/
theorem obligation_lb_Shibata2026Myopic_explicit_termination_0_at_model :
    Claims.uniform_deployment_myopic.obligation_lb_Shibata2026Myopic_explicit_termination_0
      (M := model_explicit_termination)
      (hassumptions := model_explicit_termination_assumptions_eq) :=
  model_explicit_termination_row_lb

/-- **[Shibata2026Myopic], Theorem 3, p. 514**: no number of colours suffices, at the variant's
model. -/
theorem obligation_optimal_colours_explicit_termination_at_model :
    Claims.uniform_deployment_myopic.obligation_optimal_colours_explicit_termination
      (M := model_explicit_termination)
      (hassumptions := model_explicit_termination_assumptions_eq) :=
  model_explicit_termination_row_optimal_colours

/-- **[Shibata2026Myopic], Theorem 3, p. 514**: no visibility range suffices, at the variant's
model, whose algorithms choose any visibility in `ℕ∞`. -/
theorem obligation_optimal_visibility_explicit_termination_at_model :
    Claims.uniform_deployment_myopic.obligation_optimal_visibility_explicit_termination
      (M := model_explicit_termination)
      (hassumptions := model_explicit_termination_assumptions_eq) :=
  model_explicit_termination_row_optimal_visibility

/-- Theorem 3 on the instances its outline uses: for every type of colours and every visibility,
each algorithm fails with at least two robots whose number divides the number of nodes. -/
theorem no_algorithm_divisible {C : Type u} (alg : Algo C) :
    ∃ w : World, 2 ≤ w.k ∧ w.k ∣ w.n ∧ ¬ Solves alg w := by
  by_cases hE : Solves alg worldE
  · obtain ⟨t, hterm, -⟩ := hE
    have hT : alg.term (sigma alg t).1 = true := by
      rw [← (invE alg t 0).2]; exact hterm 0
    refine ⟨worldF t, ?_, Dvd.intro_left 3 rfl, fails_F alg t hT⟩
    show 2 ≤ mF t
    unfold mF
    omega
  · exact ⟨worldE, le_rfl, dvd_rfl, hE⟩

/-- The goal is not out of reach on that class: some algorithm of the model meets it in an
admitted instance with at least two robots whose number divides the number of nodes. -/
theorem goal_met_divisible :
    QuestionOn.Met model_explicit_termination
      (fun w : World => 2 ≤ w.k ∧ w.k ∣ w.n) :=
  ⟨haltAlg, worldE, trivial, ⟨le_rfl, dvd_rfl⟩, haltAlg_solves_worldE⟩

end MobilityMatters.Survey.UniformDeploymentMyopic.RowsExplicitTermination
