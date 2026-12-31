module

public import MobilityMatters.Survey.PatternSequences.LightsAsyncModel
public import MobilityMatters.Formalization.Claims.PatternSequences.LightsAsync

@[expose] public section

/-!
# `pattern-sequences/lights-async`: the model against the generated claims

Hub task #6844; the two theorems stood in `LightsAsyncModel.lean` until 24 Dec 2026.  They read the
claims file, which imports that model since its row 1 is stated as `Theorem2`.  Source:
[Das2020Luminous] Theorem 17, p. 90595.

| source | Lean name | status |
|---|---|---|
| the model has the survey's assumptions | `model_lights_async_assumptions` | PROVED |
| row `obligation_Das2020Luminous_lights_async_0` | `row_iff_theorem17` | PROVED: equivalent to `Theorem17` |
-/

namespace MobilityMatters.Survey.PatternSequences.LightsAsyncModel

open MobilityMatters.Common MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Assemble.Plane MobilityMatters.Assemble.Plane.Compose
open MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Assemble.Plane.Assumptions MobilityMatters.Assemble.Plane.Sequence

noncomputable section

/-- The model has exactly the survey's assumptions. -/
theorem model_lights_async_assumptions : model_lights_async.assumptions = Claims.pattern_sequences.assumptions_lights_async := by
  decide

/-- The generated row over the model is Theorem 17 for one protocol. -/
theorem row_iff_theorem17 : Claims.pattern_sequences.obligation_Das2020Luminous_lights_async_0
    model_lights_async model_lights_async_assumptions ↔ Theorem17 := by
  constructor
  · rintro ⟨A, -, -, -, -, -, h⟩
    exact ⟨A, fun w hw => h ⟨w, hw⟩ trivial⟩
  · rintro ⟨A, h⟩
    exact ⟨A, trivial, trivial, trivial, trivial, ⟨⟨triWorld, triWorld_feasible⟩, trivial⟩,
      fun w _ => h w.1 w.2⟩

end
end MobilityMatters.Survey.PatternSequences.LightsAsyncModel
