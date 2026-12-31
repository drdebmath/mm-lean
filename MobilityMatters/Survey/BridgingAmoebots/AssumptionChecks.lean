module

public import MobilityMatters.Survey.BridgingAmoebots.Goal
public import MobilityMatters.Formalization.Claims.BridgingAmoebots.Stochastic

@[expose] public section

/-!
# The assumption checks of the family `BridgingAmoebots`

Moved on 12 Nov 2026 from the engines and the family's `Goal.lean`, verbatim and in
their namespaces (so their names and statements are unchanged), so that the engines
and the goals import no family's claims: a change of this family's statements
rebuilds only the files of this family (`scripts/move_checks.py`).
-/

-- from `MobilityMatters.Survey.BridgingAmoebots.Goal`
namespace MobilityMatters.Survey.BridgingAmoebots

open Classical
open MobilityMatters.Common
open MobilityMatters.Goals
open MobilityMatters.Matter
open MobilityMatters.Specs
open MobilityMatters.Formalization (Assumptions)

/-- The assumptions this file records for the variant `stochastic` are the ones the
survey records, that is, the ones of the generated file
`Claims.bridging_amoebots.assumptions_stochastic`. -/
theorem stochasticAssumptions_agrees_with_claims :
    ∀ p ∈ Claims.bridging_amoebots.assumptions_stochastic, p ∈ stochasticAssumptions := by
  simp [stochasticAssumptions, Claims.bridging_amoebots.assumptions_stochastic]

/-- The **standard values** of the family are the ones the survey records for the
standard variant. -/
theorem standardAssumptions_agrees_with_claims :
    ∀ p ∈ Claims.bridging_amoebots.assumptions_stochastic, p ∈ standardAssumptions := by
  exact stochasticAssumptions_agrees_with_claims

end MobilityMatters.Survey.BridgingAmoebots
