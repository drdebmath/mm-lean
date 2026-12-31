module

public import MobilityMatters.Survey.Rendezvous.Models.LabelledInfiniteTrees
public import MobilityMatters.Survey.Rendezvous.Models.LabelledInfiniteTreesSimultaneous
public import MobilityMatters.Survey.Rendezvous.Models.Anonymous
public import MobilityMatters.Survey.Rendezvous.Models.AnonymousTreesSimultaneous
public import MobilityMatters.Assemble.GraphAgents.RendezvousQuantities
public import MobilityMatters.Assemble.GraphAgents.PerfectlySymmetrizable
public import MobilityMatters.Assemble.GraphAgents.Delay.AtLeastDistance
public import MobilityMatters.Formalization.Framework.NatQuantity

@[expose] public section

/-!
# Models of `rendezvous` for the coverage of task #48 (step 2a, 16 Nov 2026)

New, additive module (APPROVAL #48 (1/3)–(3/3), 15 Nov 2026).  NOT GENERATED.  New model
definitions only; every existing `model_*` definition is unchanged, and each wrapper is checked by
`rfl` to extend the model it is built from.

* `model_labelled_infinite_trees_startBall`, `model_labelled_infinite_trees_simultaneous_startBall`:
  the variants' primary models (`composeDelay`, resp. `composeArbitrary`) with the quantity
  `q = startBall` (`z(d)`, `Assemble/GraphAgents/RendezvousQuantities.lean`), as a
  `Model.WithNat "startBall"` (`Formalization/Framework/NatQuantity.lean`).  Read by the lower
  bound of [Bhagat2024Deterministic] (Theorem 2.2 and Corollary 2.3).
* `model_anonymous_far`: the variant `anonymous` read over the runs whose delay is at least the
  initial distance (`composeDelayAnonFar`, `Assemble/GraphAgents/Delay/AtLeastDistance.lean`), with
  the initial distance `startDistance`.  Read by the lower bound 1 of [Pelc2019Time]
  (Theorem 4.1).  On `model_anonymous` itself `startDistance` is `0` and no algorithm meets from
  symmetric start nodes with delay `0`, so that statement is not read there.
* `model_anonymous_trees_simultaneous_feasible`: `model_anonymous_trees_simultaneous` without the
  instances whose start nodes are perfectly symmetrizable ([Fraigniaud2013Delays] Definition 1.2
  and Fact 1.1, PDF p.2 = printed p.2: "throughout the paper, we consider only non perfectly
  symmetrizable initial positions of the agents"), `Model.excluding`.  Approved as a new
  definition (APPROVAL #48 (2/3) (ii)); **no statement of this task reads it**: the gate of
  APPROVAL #48 (2/3) for the memory rows failed (see the task's submission), so they stay
  report-only.

| model | built from | check | status |
|---|---|---|---|
| `model_labelled_infinite_trees_startBall` | `model_labelled_infinite_trees`, `q = startBall` | `…_toModel` (`rfl`) | DEFINED |
| `model_labelled_infinite_trees_simultaneous_startBall` | `model_labelled_infinite_trees_simultaneous`, `q = startBall` | `…_toModel` (`rfl`) | DEFINED |
| `model_anonymous_far` | `composeDelayAnonFar axes_anonymous familyGoal parts_anonymous` | `…_assumptions`, `…_admits`, `…_startDistance` (`rfl`) | DEFINED |
| `model_anonymous_trees_simultaneous_feasible` | `model_anonymous_trees_simultaneous.excluding (¬ PerfectlySymmetrizable)` | `…_assumptions` (`rfl`) | DEFINED |
-/

namespace MobilityMatters.Survey.Rendezvous.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- **`labelled_infinite_trees` with the ball volume `z(d)`**: `model_labelled_infinite_trees` with
`q = startBall` ([Bhagat2024Deterministic] Theorem 2.2, PDF p.19 = printed p.19). -/
noncomputable def model_labelled_infinite_trees_startBall : Model.WithNat "startBall" :=
  { model_labelled_infinite_trees with q := fun w => startBall w }

/-- Forgetting the quantity `startBall` from `model_labelled_infinite_trees_startBall` gives back `model_labelled_infinite_trees` unchanged, so the wrapper only adds `q`. Proved by `rfl`. -/
theorem model_labelled_infinite_trees_startBall_toModel :
    model_labelled_infinite_trees_startBall.toModel = model_labelled_infinite_trees := rfl

/-- **`labelled_infinite_trees_simultaneous` with the ball volume `z(d)`**:
`model_labelled_infinite_trees_simultaneous` with `q = startBall` ([Bhagat2024Deterministic]
Theorem 2.2, PDF p.19 = printed p.19). -/
noncomputable def model_labelled_infinite_trees_simultaneous_startBall :
    Model.WithNat "startBall" :=
  { model_labelled_infinite_trees_simultaneous with q := fun w => startBall w }

/-- Forgetting the quantity `startBall` from `model_labelled_infinite_trees_simultaneous_startBall` gives back `model_labelled_infinite_trees_simultaneous` unchanged, so the wrapper only adds `q`. Proved by `rfl`. -/
theorem model_labelled_infinite_trees_simultaneous_startBall_toModel :
    model_labelled_infinite_trees_simultaneous_startBall.toModel =
      model_labelled_infinite_trees_simultaneous := rfl

/-- **`anonymous` over the runs whose delay is at least the initial distance** ([Pelc2019Time]
Corollary 3.1, PDF p.9 = printed p.8: these space-time initial configurations are feasible), with
the initial distance `startDistance`. -/
noncomputable def model_anonymous_far : Model :=
  Assemble.GraphAgents.Compose.composeDelayAnonFar axes_anonymous familyGoal parts_anonymous

/-- `model_anonymous_far` has the same assumptions as `model_anonymous`: restricting to runs with delay at least the initial distance changes the admitted runs, not the stated assumptions. Proved by `rfl`. -/
theorem model_anonymous_far_assumptions :
    model_anonymous_far.assumptions = model_anonymous.assumptions := rfl

/-- `model_anonymous_far` has the same `admits` predicate as `model_anonymous`: the delay restriction is not part of it. Proved by `rfl`. -/
theorem model_anonymous_far_admits : model_anonymous_far.admits = model_anonymous.admits := rfl

/-- The quantity `startDistance` of `model_anonymous_far` is the initial distance `Assemble.GraphAgentsArbitraryLabels.startDistance` between the two start nodes. Proved by `rfl`. -/
theorem model_anonymous_far_startDistance :
    model_anonymous_far.startDistance = Assemble.GraphAgentsArbitraryLabels.startDistance := rfl

/-- **`anonymous_trees_simultaneous` on feasible starts**: the instances whose start nodes are
perfectly symmetrizable ([Fraigniaud2013Delays] Definition 1.2, Fact 1.1, PDF p.2 = printed p.2)
are excluded. -/
noncomputable def model_anonymous_trees_simultaneous_feasible : Model :=
  model_anonymous_trees_simultaneous.excluding fun _ w => ¬ PerfectlySymmetrizable w

/-- `model_anonymous_trees_simultaneous_feasible` has the same assumptions as `model_anonymous_trees_simultaneous`: excluding the perfectly symmetrizable instances only removes instances, not assumptions. Proved by `rfl`. -/
theorem model_anonymous_trees_simultaneous_feasible_assumptions :
    model_anonymous_trees_simultaneous_feasible.assumptions =
      model_anonymous_trees_simultaneous.assumptions := rfl

end MobilityMatters.Survey.Rendezvous.Models
