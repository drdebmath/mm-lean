module

public import MobilityMatters.Survey.PatternSequences.Lights.Impossibility
public import MobilityMatters.Formalization.Claims.PatternSequences.LightsAsync

@[expose] public section

/-!
# `pattern-sequences/lights-async`: the impossibility row of [Das2020Luminous] Theorem 2

| source | Lean name | status |
|---|---|---|
| row `obligation_lb_Das2020Luminous_lights_async_1`; Theorem 2, p. 90581 | `lb_row1` | PROVED, with case (3) read by size (`size(S_i) = n` for some `i`), not as printed (`α(Γ) = α(S)`) |

The row is a closed proposition: it does not read the model `M`.  It speaks about FSYNC and rigid moves,
where the source claims the theorem, and about every program and every palette.  The proof is `theorem2`
of `Lights/Impossibility.lean` (hub task 6864).
-/

namespace MobilityMatters.Survey.PatternSequences.Lights

open MobilityMatters.Formalization

/-- Row 1 of the variant holds for every `M` with the assumptions of the variant. -/
theorem lb_row1 (M : Model)
    (hassumptions : M.assumptions = Claims.pattern_sequences.assumptions_lights_async) :
    Claims.pattern_sequences.obligation_lb_Das2020Luminous_lights_async_1 M hassumptions :=
  Impossibility.theorem2

end MobilityMatters.Survey.PatternSequences.Lights
