module

public import MobilityMatters.Formalization.Bound.Gathering.LightsSsync
public import MobilityMatters.Survey.Gathering.LightsSsyncHybridSolves
public import MobilityMatters.Survey.Gathering.OneColourLower
public import MobilityMatters.Survey.Gathering.TeamClass

@[expose] public section

/-!
# gathering/lights_ssync: the outstanding rows (hub task 915)

Rows of the variant "Gathering, two full lights, SSYNC, non-rigid, common chirality, team at
least 3", stated as their bound statements over the generated model `model_lights_ssync`
(`Formalization/Bound/Gathering/LightsSsync.lean`).

| source | Lean name | status |
|---|---|---|
| [Terai2023Gathering] Theorem 5 (p.20; Lemma 8 p.14 and Algorithm 1 p.15): two colours suffice, every start, fair SSYNC, non-rigid, common chirality | `obligation_Terai2023Gathering_lights_ssync_0` (from `LightsSsyncHybrid.hybrid_claimT`, hub subtasks 1971-1975) | PROVED |
| exactly 2 colours | `obligation_optimal_colours_lights_ssync` | PROVED, from the row above and the one-colour lower bound `OneColourLower.question` |

The upper bound runs the source's Algorithm 1 read local-aware (the model's view) on the
configurations it handles (collinear, or one A point and some B robot) and a two-colour pre-rule
that uses only distances and centroids (no chirality, #1974) elsewhere (`LightsSsyncHybridDefs`); the pre-rule need not be the source's
ElectOneLDS, whose non-rigid case the source only sketches.
-/

namespace MobilityMatters.Survey.Gathering.RowsLightsSsyncRemaining

open MobilityMatters.Formalization
open MobilityMatters.Survey.Gathering.Models
open MobilityMatters.Survey.Gathering.LightsSsyncHybrid

/-- **Row `obligation_Terai2023Gathering_lights_ssync_0`**: two full lights suffice for every
team of at least three robots ([Terai2023Gathering] Theorem 5, p.20). -/
theorem obligation_Terai2023Gathering_lights_ssync_0 :
    Claims.gathering.obligation_Terai2023Gathering_lights_ssync_0_at_model :=
  hybrid_claimT

/-- **Row `obligation_optimal_colours_lights_ssync`**: exactly two colours, from the upper bound
above and the one-colour impossibility (`OneColourLower.question`). -/
theorem obligation_optimal_colours_lights_ssync :
    Claims.gathering.obligation_optimal_colours_lights_ssync_at_model :=
  TeamClass.colourComplexityIsT_of_claim_question (q := 1) hybrid_claimT
    (TeamClass.questionOnT_of_exact_teams _ _ _ _ _ trivial fun j =>
      Assemble.Plane.Compose.composeT_questionOnT_colours_of_questionOn _ _ _ j 1
        OneColourLower.question)

end MobilityMatters.Survey.Gathering.RowsLightsSsyncRemaining
