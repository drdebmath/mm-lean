module

public import MobilityMatters.Survey.BlackHoleSearch.GeneratedShape
public import MobilityMatters.Papers.BlackHoleIgnoranceSafety
public import MobilityMatters.Survey.BlackHoleSearch.Lemmas.DegreeClassCost

@[expose] public section

/-!
# Conditional bridge for Ignorance

This file does not construct Ignorance.  It isolates the exact engine-level cost
certificate sufficient for the degree-class claim, and records why the time lower
bound remains vacuous even if that claim is eventually proved.

**The goal is the covering walk since 10 Nov 2026** (`Assemble.BlackHole.coverGoal`,
`proof/bhs-goal-repair.md`): in `model_async_whiteboards` the certificate
`CostBound axes_async_whiteboards alg w m` reads `SolvedCover` (every survivor stops with a walk
that avoids the black hole and passes through every other node, after at most `m` moves), not
`Solved`.  With the old goal the certificate was unattainable for every degree class `d ≥ 4`
(`BlackHoleNoLinkCertificate.no_protocol_knows_a_link`); with the covering goal it is what the
repaired protocol Ignorance-R of `proof/bhs-ignorance-repair.md` (§3–§4) is designed to meet.
The statements below are unchanged.

| source | Lean name | status |
|---|---|---|
| [Dobrev2006Searching] Thm 3.7 p.15, reduced to a cost certificate per degree class | `result_of_degree_class_cost` (= `DegreeClassCost.result_of_degree_class_cost`) | PROVED (CONDITIONAL: the certificate; discharged by Ignorance-R in `GeneratedIgnoranceR.result_async_whiteboards`) |
| diagnostic: the degree-class claim gives no global solver | `degree_class_claim_does_not_supply_global_solver` | PROVED |
| diagnostic: the legacy optimality proposition is its upper half | `optimal_iff_upper_shape` | PROVED |
-/

namespace MobilityMatters.Survey.BlackHoleSearch.GeneratedIgnorance

open MobilityMatters.Formalization MobilityMatters.Papers.BlackHoleModel
open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Survey.BlackHoleSearch.Models

/- `solves_of_cost` (a positive team with a cost certificate solves the instance) and
`result_of_degree_class_cost` (a uniform quadratic cost certificate per degree class discharges
the survey claim; the certificate is discharged by Ignorance-R,
`GeneratedIgnoranceR.result_async_whiteboards`): the one copy is `Lemmas/DegreeClassCost.lean`
(hub task 451), re-exported here under the old names. -/
export MobilityMatters.Survey.BlackHoleSearch.DegreeClassCost (solves_of_cost
  result_of_degree_class_cost)

/-- The existing no-solver theorem still applies even under the degree-class
upper-bound claim: it does not produce one fixed team for all degrees. -/
theorem degree_class_claim_does_not_supply_global_solver
    (_h : Claims.black_hole_search.obligation_Dobrev2006Searching_async_whiteboards_0
      model_async_whiteboards model_async_whiteboards_assumptions) :
    ∀ alg : model_async_whiteboards.Algo,
      ∃ w, model_async_whiteboards.admits alg w ∧ ¬ model_async_whiteboards.Solves alg w :=
  GeneratedShape.no_solver_async_whiteboards

/-- The **legacy** (before 11 Nov 2026) optimality proposition is equivalent to its upper half:
its lower half was true only because the global-solver quantifier is empty.  This equivalence is
a model-shape diagnostic, not an optimality result; the generated row is now stated per degree
class (`GeneratedWhiteboardsTime.row_optimal_time`). -/
theorem optimal_iff_upper_shape :
    (Claims.black_hole_search.obligation_Dobrev2006Searching_async_whiteboards_0
        model_async_whiteboards model_async_whiteboards_assumptions ∧
      GeneratedShape.legacy_lb_async_whiteboards_1 model_async_whiteboards) ↔
      Claims.black_hole_search.obligation_Dobrev2006Searching_async_whiteboards_0
        model_async_whiteboards model_async_whiteboards_assumptions := by
  constructor
  · intro h
    exact h.1
  · intro h
    exact ⟨h, GeneratedShape.lb_async_whiteboards_time_vacuous⟩

#print axioms solves_of_cost
#print axioms result_of_degree_class_cost
#print axioms degree_class_claim_does_not_supply_global_solver
#print axioms optimal_iff_upper_shape

end MobilityMatters.Survey.BlackHoleSearch.GeneratedIgnorance
