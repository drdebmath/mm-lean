module

public import MobilityMatters.Survey.PatternSequences.Goal
public import MobilityMatters.Formalization.Claims.PatternSequences

@[expose] public section

/-!
# The assumption checks of the family `PatternSequences`

Moved on 12 Nov 2026 from the engines and the family's `Goal.lean`, verbatim and in
their namespaces (so their names and statements are unchanged), so that the engines
and the goals import no family's claims: a change of this family's statements
rebuilds only the files of this family (`scripts/move_checks.py`).
-/

-- from `MobilityMatters.Survey.PatternSequences.Goal`
namespace MobilityMatters.Survey.PatternSequences

open Classical
open MobilityMatters.Common (System Algorithm Execution Configuration)
open MobilityMatters.Goals
open MobilityMatters.Plane
open MobilityMatters.Specs
open MobilityMatters.Survey
variable {n : ℕ}

/-- The defaults agree with the assumptions the survey records for the standard
variant `ssync-chirality`. -/
theorem defaultAssumptions_agrees :
    ("body", "point") ∈ Claims.pattern_sequences.assumptions_ssync_chirality ∧
      ("visibility", "unlimited") ∈ Claims.pattern_sequences.assumptions_ssync_chirality ∧
      ("opacity", "transparent") ∈ Claims.pattern_sequences.assumptions_ssync_chirality ∧
      ("faults", "none") ∈ Claims.pattern_sequences.assumptions_ssync_chirality ∧
      ("scheduler", "ssync") ∈ Claims.pattern_sequences.assumptions_ssync_chirality ∧
      ("frames", "chirality") ∈ Claims.pattern_sequences.assumptions_ssync_chirality ∧
      ("movement", "rigid") ∈ Claims.pattern_sequences.assumptions_ssync_chirality := by
  simp [Claims.pattern_sequences.assumptions_ssync_chirality]

/-- The assumptions the survey records for the variant `lights-async`: the
robots carry a **light** and agree on their **chirality**. -/
theorem lights_async_assumptions :
    ("memory", "lights") ∈ Claims.pattern_sequences.assumptions_lights_async ∧
      ("frames", "chirality") ∈ Claims.pattern_sequences.assumptions_lights_async ∧
      ("body", "point") ∈ Claims.pattern_sequences.assumptions_lights_async := by
  simp [Claims.pattern_sequences.assumptions_lights_async]

/-- The assumptions the survey records for the variant `dancing-sequential`: the
**sequential** scheduler and **strong** multiplicity detection. -/
theorem dancing_sequential_assumptions :
    ("scheduler", "sequential") ∈ Claims.pattern_sequences.assumptions_dancing_sequential ∧
      ("multiplicity", "strong") ∈ Claims.pattern_sequences.assumptions_dancing_sequential ∧
      ("memory", "lights") ∈ Claims.pattern_sequences.assumptions_dancing_sequential := by
  simp [Claims.pattern_sequences.assumptions_dancing_sequential]

end MobilityMatters.Survey.PatternSequences
