module

public import MobilityMatters.Survey.HybridMaintenance.Models.Line
public import MobilityMatters.Formalization.Claims.HybridMaintenance.Line

@[expose] public section

/-!
# The checks of the model of the variant `line` of the family `hybrid-maintenance` against its claims

Hand-written with the model (hub task #822, 9 Dec 2026), in the layout of the generated
`Models/Assumptions/<Variant>.lean` files: the model file imports no claims, this file binds the
variant's rows to `model_line`.

| row | source | Lean | status |
|---|---|---|---|
| `obligation_Nokhanji2023Dynamic_line_0` | [Nokhanji2023Dynamic] Theorem 3, p.27 | `model_line_row0` | STATED ONLY (DLR1 not formalised) |
| lower bound, Theorem 2 p.23 | trajectory property | none | WITHHELD (not a bound on `time`) |
| optimality `time` | unknown | none | nothing to state |
| `open_line_hybrid_maintenance_0` | open question | none | text only (a comment in the claims file) |
-/

namespace MobilityMatters.Survey.HybridMaintenance.Models

open MobilityMatters.Formalization

/-- The **assumptions** of the model of the variant "Line, one agent" of the family
`hybrid-maintenance` are the ones the survey records for it. -/
theorem model_line_assumptions :
    model_line.assumptions = Claims.hybrid_maintenance.assumptions_line := by
  decide

/-- **Row R1 over the model** ([Nokhanji2023Dynamic] Theorem 3, p.27): there is a one-robot
finite automaton that admits a world and solves Dynamic Line Maintenance on every admitted world
(start on LastNode, any fault schedule, every fair SSYNC schedule; Lemma 2's `n > f` inside the
goal). STATED ONLY: algorithm DLR1 is not formalised. -/
def model_line_row0 : Prop :=
  Claims.hybrid_maintenance.obligation_Nokhanji2023Dynamic_line_0 model_line model_line_assumptions

end MobilityMatters.Survey.HybridMaintenance.Models
