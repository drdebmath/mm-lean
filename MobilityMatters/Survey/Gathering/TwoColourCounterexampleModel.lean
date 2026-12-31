module

public import MobilityMatters.Variants.Gathering.TwoColourCounterexample
public import MobilityMatters.Survey.Gathering.TwoColourNativeLift
public import MobilityMatters.Survey.Gathering.ThreeColourSolves

@[expose] public section

/-!
# Algorithm 1 of Terai--Wada--Katayama does not gather in the survey's model

Source: Terai2023Gathering, Algorithm 1 (PDF p. 15) and Theorem 5 (p. 20), in the
paper's own model (SSYNC, fair, non-rigid, full lights with two colours, set-view,
local-unaware, pp. 6--9). The three-robot fair SSYNC execution of
`Variants/Gathering/TwoColourCounterexample.lean` starts from three distinct
collinear points with every light A (an onLDS configuration, the input promise of
Algorithm 1) and never gathers. Lifted to the native engine
(`TwoColourNativeLift.lean`), it shows that the transcription `planeAlgorithm 3`
of Algorithm 1 does not solve that instance of the generated model
`(Compose.compose axes_lights_ssync goal_lights_ssync parts_lights_ssync)` (full lights, SSYNC,
  common chirality, non-rigid moves,
team three-plus).

| Source item | Lean declaration | Status |
|---|---|---|
| Lemma 12 (b) overlooks an inactive B robot at an endpoint | `TwoColourProgram.rule_c3_1`, `rule_c4_1` | PROVED (the rule table sends it to the other endpoint) |
| a fair SSYNC execution of Algorithm 1 that never gathers | `TwoColourProgram.step`, `σ_isSSync`, `not_gathers` | PROVED |
| the same execution in the native engine, chirality frames | `TwoColourNativeLift.lift` | PROVED |
| Theorem 5 by Algorithm 1 | `algorithm_fails` | NEGATED for the source algorithm: it does not solve an admitted injective instance |
| the survey claim "two colours suffice" | `obligation_Terai2023Gathering_lights_ssync_0` | NOT decided: another two-colour program may exist |

The world of the counterexample is admitted by the model (`algorithm_admitted`),
its start is injective (`start_injective`), so the failure is not an artefact of a
degenerate instance.
-/

namespace MobilityMatters.Survey.Gathering.TwoColourCounterexampleModel

open Classical MobilityMatters MobilityMatters.Plane MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.Gathering.Models
open MobilityMatters.Variants.Gathering.TwoColourProgram
open MobilityMatters.Survey.Gathering.TwoColourNativeLift

/-- The instance of the counterexample: the three collinear starting points
`0 < 1 < 6`, no pattern (gathering ignores it). -/
noncomputable def instance3 : PlaneInstance 3 := ⟨fun i => (cfg 0 i).1, 0⟩

theorem instance3_start (i : Fin 3) : instance3.start i = start i := by
  simp [instance3, cfg_zero]

/-- The world is well formed for the full-light SSYNC gathering model. -/
theorem world_wellFormed :
    parts_lights_ssync.WellFormed axes_lights_ssync goal_lights_ssync ⟨3, instance3⟩ :=
  wellFormed (by norm_num) _

/-- The world of the counterexample, as an element of the model's `World`. -/
noncomputable def world3 : (Compose.compose axes_lights_ssync goal_lights_ssync
    parts_lights_ssync).World := ⟨⟨3, instance3⟩, world_wellFormed⟩

/-- The source algorithm, with its admissibility certificate, as an element of
the model's `Algo`. -/
noncomputable def algorithm3 : (Compose.compose axes_lights_ssync goal_lights_ssync
    parts_lights_ssync).Algo :=
  ⟨3, PlaneProgram.ofAlgo (planeAlgorithm 3),
    Compose.Parts.admissible_ofAlgo _ _ (planeAlgorithm_admissible 3 (by norm_num)).1
      (planeAlgorithm_admissible 3 (by norm_num)).2.1 (planeAlgorithm_admissible 3 (by
          norm_num)).2.2⟩

/-- The model admits the algorithm on the world of the counterexample. -/
theorem algorithm_admitted : (Compose.compose axes_lights_ssync goal_lights_ssync
    parts_lights_ssync).admits algorithm3 world3 := rfl

/-- The start of the counterexample has three distinct occupied points. -/
theorem world3_start_injective : Function.Injective world3.1.2.start := by
  intro i j h
  apply start_injective
  rw [← instance3_start i, ← instance3_start j]
  exact h

/-- **Algorithm 1 of Terai2023Gathering does not solve Gathering** in the survey's
model of full-light SSYNC gathering: the admitted injective three-robot instance
`world3` has a fair SSYNC execution, with common chirality and non-rigid moves
of minimum distance 1, that never gathers. -/
theorem algorithm_fails : ¬ (Compose.compose axes_lights_ssync goal_lights_ssync
    parts_lights_ssync).Solves algorithm3 world3 :=
  not_solves (by norm_num) cfg σ τ step σ_isSSync
    (fun i => by simp [cfg_zero]) not_gathers world_wellFormed

/-- The fixed transcription of Algorithm 1 fails the uniform admitted-world
specification. This negates only this program, not the existence of another
2-colour solver. The witness is the distinct-start world `world3`. -/
theorem algorithm_not_uniform :
    ¬ ∀ w : (Compose.compose axes_lights_ssync goal_lights_ssync parts_lights_ssync).World,
      (Compose.compose axes_lights_ssync goal_lights_ssync parts_lights_ssync).admits algorithm3 w
          → (Compose.compose axes_lights_ssync goal_lights_ssync parts_lights_ssync).Solves
          algorithm3 w := by
  intro h
  exact algorithm_fails (h world3 algorithm_admitted)

/-- The same counterexample world is not an unsolvable instance of the model:
its existing three-colour program is admitted and solves it. This does not
establish that two colours suffice. -/
theorem counterexample_world_has_solver :
    ∃ a : (Compose.compose axes_lights_ssync goal_lights_ssync parts_lights_ssync).Algo,
      (Compose.compose axes_lights_ssync goal_lights_ssync parts_lights_ssync).colours a = 3 ∧
          (Compose.compose axes_lights_ssync goal_lights_ssync parts_lights_ssync).admits a world3 ∧
      (∀ w, (Compose.compose axes_lights_ssync goal_lights_ssync parts_lights_ssync).admits a w →
          (Compose.compose axes_lights_ssync goal_lights_ssync parts_lights_ssync).Solves a w) := by
  refine ⟨MobilityMatters.Variants.Gathering.ThreeColourWitness.algorithm, rfl, rfl, ?_⟩
  exact MobilityMatters.Survey.Gathering.ThreeColourSolves.algorithm_solves

end MobilityMatters.Survey.Gathering.TwoColourCounterexampleModel
