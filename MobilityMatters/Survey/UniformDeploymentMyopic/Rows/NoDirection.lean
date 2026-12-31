module

public import MobilityMatters.Survey.UniformDeploymentMyopic.Models.NoDirection

@[expose] public section

/-!
# The rows of the variant `no-direction` of the family `uniform-deployment-myopic`

Hub task #6104.  Source: [Shibata2026Myopic], Theorem 1 (p. 513): without a common sense of
direction no algorithm achieves uniform deployment, even for FSYNC robots with infinite
visibility range and infinitely many colours.  The paper omits the proof (outline only).

| source | Lean (namespace `RowsNoDirection`) | status |
|---|---|---|
| Thm 1, p. 513, row `lb_Shibata2026Myopic_no_direction_0` | `obligation_lb_Shibata2026Myopic_no_direction_0_at_model` | PROVED |
| Thm 1, p. 513, row `optimal_colours_no_direction` | `obligation_optimal_colours_no_direction_at_model` | PROVED |
| Thm 1, p. 513, row `optimal_visibility_no_direction` | `obligation_optimal_visibility_no_direction_at_model` | PROVED |
| Thm 1, p. 513, any colour type and any visibility, one instance for all algorithms | `one_world_defeats_every_algorithm` | PROVED |
| the model is not degenerate (not in the paper) | `rows_at_model_met`, `rows_at_model_inhabited` | PROVED |

## Where the proof is

The mathematical argument is not in this file.  It is `Models.NoDirection.fails_S` in the model
file (hub task #838): on `12` nodes, `4` robots at `0, 2, 6, 8` with mirrored orientations keep
equal views for ever, and no configuration they reach is uniform.  This file states the rows at
the model and adds the witnesses.

## Declared deviations

* The generated file `Formalization/Bound/UniformDeploymentMyopic/NoDirection.lean`, with the
  propositions `Claims.uniform_deployment_myopic.<row>_at_model`, does not exist (the model is
  hand-written and not registered with the generator).  Each row is therefore stated as the
  survey's obligation applied to `model_no_direction` and its assumptions theorem.
* The three obligations are the same proposition, `Question M finite finite finite finite`: no
  algorithm of the model meets the goal in every admitted instance.  No measure is bounded, so the
  model's junk measures (`colours = 0`, `time = 0`, `timeBounded = False`) are not read.
* `model_no_direction` fixes the palette `ℕ`; `one_world_defeats_every_algorithm` covers every
  colour type.  The visibility ranges over `ℕ∞` in both, `⊤` included.
* The goal is quiescent uniform deployment (Definition 2, p. 513).
-/

namespace MobilityMatters.Survey.UniformDeploymentMyopic.RowsNoDirection

open MobilityMatters.Formalization
open MobilityMatters.Survey.UniformDeploymentMyopic.Models.NoDirection

universe u

/-- [Shibata2026Myopic], Theorem 1 (p. 513), with its quantifiers in the strongest order: one
instance (ring, team, start and orientations) defeats every algorithm, over every colour type and
with every visibility range. -/
theorem one_world_defeats_every_algorithm :
    ∃ w : World, ∀ (C : Type u) (alg : Algo C), ¬ Solves alg w :=
  ⟨worldS, fun _ alg => fails_S alg⟩

/-- The survey's lower bound row 0 ([Shibata2026Myopic], Theorem 1, p. 513) at the variant's
model: no algorithm meets the goal in every instance. -/
theorem obligation_lb_Shibata2026Myopic_no_direction_0_at_model :
    Claims.uniform_deployment_myopic.obligation_lb_Shibata2026Myopic_no_direction_0
      model_no_direction model_no_direction_assumptions_eq :=
  model_no_direction_question

/-- The survey's optimality row for `colours` at the variant's model: impossible, whatever the
number of colours ([Shibata2026Myopic], Theorem 1, p. 513). -/
theorem obligation_optimal_colours_no_direction_at_model :
    Claims.uniform_deployment_myopic.obligation_optimal_colours_no_direction
      model_no_direction model_no_direction_assumptions_eq :=
  model_no_direction_question

/-- The survey's optimality row for `visibility` at the variant's model: impossible, whatever the
visibility range ([Shibata2026Myopic], Theorem 1, p. 513). -/
theorem obligation_optimal_visibility_no_direction_at_model :
    Claims.uniform_deployment_myopic.obligation_optimal_visibility_no_direction
      model_no_direction model_no_direction_assumptions_eq :=
  model_no_direction_question

/-- The goal can be met in the model: the algorithm that never moves solves an admitted instance
that starts uniform.  So the rows do not hold because the goal is out of reach everywhere. -/
theorem rows_at_model_met : QuestionOn.Met model_no_direction (fun _ => True) :=
  ⟨stayAlg, worldU, trivial, trivial, stayAlg_solves_worldU⟩

/-- Some algorithm of the model admits an instance. -/
theorem rows_at_model_inhabited : QuestionOn.Inhabited model_no_direction (fun _ => True) :=
  rows_at_model_met.inhabited

end MobilityMatters.Survey.UniformDeploymentMyopic.RowsNoDirection
