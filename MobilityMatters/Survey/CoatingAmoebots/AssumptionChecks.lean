module

public import MobilityMatters.Survey.CoatingAmoebots.Goal
public import MobilityMatters.Formalization.Claims.CoatingAmoebots.Silbot
public import MobilityMatters.Formalization.Claims.CoatingAmoebots.Universal

@[expose] public section

/-!
# The assumption checks of the family `CoatingAmoebots`

Moved on 12 Nov 2026 from the engines and the family's `Goal.lean`, verbatim and in
their namespaces (so their names and statements are unchanged), so that the engines
and the goals import no family's claims: a change of this family's statements
rebuilds only the files of this family (`scripts/move_checks.py`).
-/

-- from `MobilityMatters.Survey.CoatingAmoebots.Goal`
namespace MobilityMatters.Survey.CoatingAmoebots

open Classical
open MobilityMatters.Common
open MobilityMatters.Goals
open MobilityMatters.Matter
open MobilityMatters.Specs

/-- The assumptions this file records for the two variants are the ones the survey
records, that is, the ones of the generated file `Claims.coating_amoebots`. -/
theorem surveyAssumptions_agree :
    surveyAssumptions "universal" = Claims.coating_amoebots.assumptions_universal ∧
      surveyAssumptions "silbot" = Claims.coating_amoebots.assumptions_silbot := by
  exact ⟨rfl, rfl⟩

/-- The **standard values** of the family contain every assumption the survey records
for the standard variant `universal`. -/
theorem standardAssumptions_agrees :
    ∀ p ∈ Claims.coating_amoebots.assumptions_universal, p ∈ standardAssumptions := by
  intro p hp
  simp only [Claims.coating_amoebots.assumptions_universal, List.mem_cons,
    List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;>
    simp [standardAssumptions, variantAssumptions, surveyAssumptions, defaultsFor]

end MobilityMatters.Survey.CoatingAmoebots
