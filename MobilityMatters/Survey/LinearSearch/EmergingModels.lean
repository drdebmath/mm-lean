module

public import MobilityMatters.Assemble.Search.Emergence
public import MobilityMatters.Assemble.Search.Assumptions.Model.Communication.Wireless
public import MobilityMatters.Assemble.Search.Assumptions.Family.Robots.Two
public import MobilityMatters.Assemble.Search.Assumptions.Family.Robots.Three
public import MobilityMatters.Survey.LinearSearch.Models.Line
public import MobilityMatters.Formalization.Claims.LinearSearch.LineEmerging
public import MobilityMatters.Formalization.Claims.LinearSearch.LineTwoEmerging
public import MobilityMatters.Formalization.Claims.LinearSearch.LineThreeEmerging

@[expose] public section

/-!
# The models of the emerging-target variants of `linear-search`

One, two and three robots on a line whose target appears at a time `τ ≥ 0` chosen by the adversary,
over the engine `Assemble/Search/Emergence.lean` (hub task 349; source contracts: hub tasks 869 to
871).  `scripts/formalize.py` binds the rows to these models (`HAND_WRITTEN_BINDINGS`).

| Source | Lean name | Status |
|---|---|---|
| the models ([Georgiou2026Emerging] Sect. 2, pp. 5-7) | `model_line_emerging`, `model_line_two_emerging`, `model_line_three_emerging` | DEFINED |
| the survey's assumptions of the variant | `model_<variant>_assumptions` | PROVED |

## Conventions

* The measure is the fully-informed ratio, time over `max{|x|, τ}`, with `|x| ≥ 1`.
* One robot searches; two and three robots are wireless and all of them reach the target.
* A strategy reads neither the target nor `τ` before the first detection.  Randomised strategies are
  not modelled.
-/

namespace MobilityMatters.Survey.LinearSearch.EmergingModels

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search.Emergence

/-- The meanings of the assumptions of two wireless robots on the line; the other values are those of
the classical variant `line`. -/
noncomputable def parts_line_two_emerging : Assemble.Search.Compose.Parts :=
  { MobilityMatters.Survey.LinearSearch.Models.parts_line with
    communication := Assemble.Search.Assumptions.Model.Communication.Wireless.meaning
    robots := Assemble.Search.Assumptions.Family.Robots.Two.meaning
    goal := Assemble.Search.Assumptions.Family.LinearSearch.Goal.Evacuation.meaning }

/-- The meanings of the assumptions of three wireless robots on the line. -/
noncomputable def parts_line_three_emerging : Assemble.Search.Compose.Parts :=
  { MobilityMatters.Survey.LinearSearch.Models.parts_line with
    communication := Assemble.Search.Assumptions.Model.Communication.Wireless.meaning
    robots := Assemble.Search.Assumptions.Family.Robots.Three.meaning
    goal := Assemble.Search.Assumptions.Family.LinearSearch.Goal.Evacuation.meaning }

/-- The model of the variant `line_emerging`: the classical parts with an emerging target. -/
noncomputable def model_line_emerging : Model :=
  emergingModel Claims.linear_search.assumptions_line_emerging
    MobilityMatters.Survey.LinearSearch.Models.parts_line .search

theorem model_line_emerging_assumptions :
    model_line_emerging.assumptions = Claims.linear_search.assumptions_line_emerging := rfl

/-- The model of the variant `line_two_emerging`. -/
noncomputable def model_line_two_emerging : Model :=
  emergingModel Claims.linear_search.assumptions_line_two_emerging parts_line_two_emerging .evacuation

theorem model_line_two_emerging_assumptions :
    model_line_two_emerging.assumptions = Claims.linear_search.assumptions_line_two_emerging := rfl

/-- The model of the variant `line_three_emerging`. -/
noncomputable def model_line_three_emerging : Model :=
  emergingModel Claims.linear_search.assumptions_line_three_emerging parts_line_three_emerging
    .evacuation

theorem model_line_three_emerging_assumptions :
    model_line_three_emerging.assumptions = Claims.linear_search.assumptions_line_three_emerging := rfl

end MobilityMatters.Survey.LinearSearch.EmergingModels
