module

public import MobilityMatters.Survey.Rendezvous.Models.InfiniteDegrees
public import MobilityMatters.Survey.Rendezvous.DelayRowsWalk
public import MobilityMatters.Survey.Rendezvous.Models.Assumptions.InfiniteDegrees

@[expose] public section

/-!
# Row 7 of `verify/survey/rendezvous.md`, as generated, for every start delay (13 Nov 2026)

`Claims.rendezvous.obligation_Pattanayak2024Treasure_infinite_degrees_0` over the generated model
`model_infinite_degrees` (`Assemble.GraphAgentsDelay.assemble axes_infinite_degrees familyGoal`:
the axes of `labelled` with `graph-size = countable`; the instances of the engine are finite,
`GraphAgentInstance.n`, so the admitted instances are the connected finite port-labelled graphs).
Every bound is `Bound.finite`; the algorithm is `dAlgorithm` (`DelayRowsWalk.lean`).
-/

namespace MobilityMatters.Survey.Rendezvous.DelayRows

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Rendezvous.Models

/-- The witness: the two-node path, labels `1, 2`, is admitted. -/
theorem infinite_degrees_admits_twoPathL :
    model_infinite_degrees.admits (dAlgoOf axes_infinite_degrees) twoPathL :=
  ⟨rfl, twoPathL_ok axes_infinite_degrees rfl rfl rfl rfl rfl rfl rfl⟩

/-- **`dAlgorithm` solves every instance of `model_infinite_degrees` it admits, whatever the
delay.** -/
theorem infinite_degrees_solves (w : GraphAgentInstance)
    (hw : model_infinite_degrees.admits (dAlgoOf axes_infinite_degrees) w) :
    model_infinite_degrees.Solves (dAlgoOf axes_infinite_degrees) w := by
  obtain ⟨hteam, hinst⟩ := hw
  obtain ⟨-, hidsOk, -, -, -, -, hconn, -⟩ := hinst
  exact d_solves axes_infinite_degrees rfl rfl w hteam hidsOk (hconn trivial)

/-- **Row 7**: [Pattanayak2024Treasure] Theorem 3.1 (time bound not stated in this model), over
the generated model with the start delay, exactly as generated. -/
theorem obligation_Pattanayak2024Treasure_infinite_degrees_0 :
    Claims.rendezvous.obligation_Pattanayak2024Treasure_infinite_degrees_0
      model_infinite_degrees model_infinite_degrees_assumptions :=
  ⟨dAlgoOf axes_infinite_degrees, trivial, trivial, trivial, trivial,
    ⟨_, infinite_degrees_admits_twoPathL⟩, infinite_degrees_solves⟩

end MobilityMatters.Survey.Rendezvous.DelayRows
