module

public import MobilityMatters.Survey.Gathering.DefectedView
public import MobilityMatters.Formalization.Claims.Gathering.DefectedDistanceFsync

@[expose] public section

/-!
# The model of the variant `defected_distance_fsync` of the family `gathering` (hub task 7284)

[Kim2023Gathering] (OPODIS 2022, LIPIcs 253:14), Section 2 (pp. 14:3-14:5): the distance-based
`(n, n - 2)`-defected view, FSYNC, rigid moves, no agreement on the frames, oblivious robots.
No new semantics: the model is the accepted leaf model `DefectedView.defectedModel` (hub task 815,
source contract hub task 854) at the survey's assumptions, with `K = n - 2` and teams of three
robots or more. `K = n - 2` gives the source's `(4, 2)` (Theorem 17), `(3, 1)` (Theorem 18) and
`(n, n - 2)` (Theorem 7) models. Smaller `K` is the survey's open question and is not modelled.

| item | Lean | status |
|---|---|---|
| the model | `model_defected_distance_fsync` | DEFINED |
| its assumptions are the survey's | `model_defected_distance_fsync_assumptions` | PROVED |
-/

namespace MobilityMatters.Survey.Gathering.Models

open MobilityMatters.Formalization

/-- The **model** of the variant `defected_distance_fsync` of the family `gathering`: the
distance-based `(n, n - 2)`-defected view of [Kim2023Gathering] in rigid FSYNC rounds, for teams of
three robots or more. -/
noncomputable def model_defected_distance_fsync : Model :=
  DefectedView.defectedModel Claims.gathering.assumptions_defected_distance_fsync (fun n => n - 2) 3

/-- The assumptions of the model are the ones the survey records. -/
theorem model_defected_distance_fsync_assumptions :
    model_defected_distance_fsync.assumptions =
      Claims.gathering.assumptions_defected_distance_fsync := rfl

end MobilityMatters.Survey.Gathering.Models
