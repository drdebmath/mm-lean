module

public import MobilityMatters.Survey.MutualVisibility.Rows.LightsFsyncChirality.Vaidyanathan2015Log

@[expose] public section

/-!
# Mutual visibility, variant "Lights, FSYNC, rigid, chirality": the derived rows (hub task #923)

The source row is proved in its own file (subtask #1710 of #923); this file derives the
optimality row, which the generator states as the same proposition, over the same model
`model_lights_fsync_chirality`.

| source | row | Lean | status |
|---|---|---|---|
| [Vaidyanathan2015Log] Thm 11 p10 (N ≥ 4, 12 colours, O(log N) rounds) | `obligation_Vaidyanathan2015Log_lights_fsync_chirality_0_at_model` | `Vaidyanathan2015Log.obligation_Vaidyanathan2015Log_lights_fsync_chirality_0_discharged` (#1710) | PROVED (subtask #1710, solver #1741) |
| survey optimality of colours, Θ(1) (upper half only, as generated) | `obligation_optimal_colours_lights_fsync_chirality_at_model` | `obligation_optimal_colours_lights_fsync_chirality_discharged` | PROVED (the row of #1710, same proposition) |
| survey optimality of time | -- | -- | unknown in the survey; no proposition |
| open question (round lower bound, dropping chirality) | `open_lights_fsync_chirality_mutual_visibility_0` | -- | text only |

The survey records no colour lower bound for this variant; the lower half of the `Θ(1)` is
not stated (generated docstring).
-/

namespace MobilityMatters.Survey.MutualVisibility.LightsFsyncChirality.Remaining

open MobilityMatters.Formalization

/-- **Colour optimality (survey, Θ(1))**: the generated statement is the conjunction of the single
row [Vaidyanathan2015Log] Theorem 11, i.e. the same proposition. -/
theorem obligation_optimal_colours_lights_fsync_chirality_discharged :
    Claims.mutual_visibility.obligation_optimal_colours_lights_fsync_chirality_at_model :=
  Vaidyanathan2015Log.obligation_Vaidyanathan2015Log_lights_fsync_chirality_0_discharged

end MobilityMatters.Survey.MutualVisibility.LightsFsyncChirality.Remaining
