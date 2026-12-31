module

public import MobilityMatters.Survey.UniformCircleFormation.Rows.OpaqueLightsConstant

@[expose] public section

/-!
# Uniform circle formation, opaque robots with lights, ASYNC: O(n) epochs with O(1) colours (hub task #6288)

| Source | Lean name (the row states `Claims.uniform_circle_formation.<row>_at_model`) | Status |
|---|---|---|
| [Feletti2023Schedulers] ASYNC part, p. 23 | `obligation_Feletti2023Schedulers_opaque_lights_0_discharged` | PROVED (the bound; from the O(1) solver of #6287, not the source's algorithm; collision-freedom is not in the goal, D2) |

**Where the bound comes from.** The row follows from the solver in O(1) epochs with O(1) colours,
`OpaqueLightsConstant.solvable_regular` (hub task #6287): a constant number of epochs is `O(n)`. The
algorithm of [Feletti2023Schedulers], which needs `O(n)` epochs in the worst case (p. 23), is not
formalised, and this file does not verify it. The solver used is existential: it is noncomputable, uses
the axiom of choice, and robots read and reach exact real positions (see the docstring of
`OpaqueLightsConstant`).

**Declared deviations of the model** (audit #322). D1: none, the frame of a robot is fixed for the run,
as in the papers. D2: the goal does not ask for collision-freedom, which the paper also claims. D3: teams
of at least three. D4: the light is set at *Compute*. D5: one palette for all teams.

**Imports.** The closure is 61 files, one over the budget: `OpaqueLightsConstant` is itself at 60. The
coordinator announced a waiver for this file (ruling on #6288, 23 Dec 2026).
-/

namespace MobilityMatters.Survey.UniformCircleFormation.Rows.OpaqueLightsLinear

open MobilityMatters.Formalization
open MobilityMatters.Survey.UniformCircleFormation.Rows.OpaqueLightsConstant

/-- **[Feletti2023Schedulers]**, ASYNC part (p. 23): O(n) epochs with O(1) colours, at the variant's
model. The solver is the O(1)-epoch one of `OpaqueLightsConstant`, not the algorithm of the source. -/
theorem obligation_Feletti2023Schedulers_opaque_lights_0_discharged :
    Claims.uniform_circle_formation.obligation_Feletti2023Schedulers_opaque_lights_0_at_model :=
  constant_time_implies_bigO _ _ _ _ _ (claim_of_solvable solvable_regular)

end MobilityMatters.Survey.UniformCircleFormation.Rows.OpaqueLightsLinear
