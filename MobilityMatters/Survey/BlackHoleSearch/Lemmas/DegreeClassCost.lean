module

public import MobilityMatters.Survey.BlackHoleSearch.Models.AsyncWhiteboards
public import MobilityMatters.Survey.BlackHoleSearch.Models.Assumptions.AsyncWhiteboards
public import MobilityMatters.Formalization.Claims.BlackHoleSearch.AsyncWhiteboards

@[expose] public section

/-!
# Black hole search, `async-whiteboards`: from a cost certificate per degree class to the row (hub task 451)

A lemma file of the family (variant `async-whiteboards`, model `Models.model_async_whiteboards`):
it reduces the result row `obligation_Dobrev2006Searching_async_whiteboards_0` to an
engine-level cost certificate, one uniform quadratic bound per degree class.  The certificate
is discharged by Ignorance-R (`IgnoranceRCoded.ignoranceRAlgo_cost`), in
`GeneratedIgnoranceR.result_async_whiteboards` and `RowsAsyncWhiteboards.upper_async_whiteboards`.
One copy, shared by `GeneratedIgnorance.lean` (where it was written) and
`Rows/AsyncWhiteboards.lean` (which used to repeat it).

| source | Lean name | status |
|---|---|---|
| (glue) a positive team with a cost certificate solves the instance | `solves_of_cost` | PROVED |
| [Dobrev2006Searching] Thm 3.7 p.15, reduced to a cost certificate per degree class | `result_of_degree_class_cost` | PROVED (CONDITIONAL: the certificate, discharged by Ignorance-R) |
-/

namespace MobilityMatters.Survey.BlackHoleSearch.DegreeClassCost

open MobilityMatters.Formalization MobilityMatters.Papers.BlackHoleModel
open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Survey.BlackHoleSearch.Models

/-- A positive team with a cost certificate solves the instance. -/
theorem solves_of_cost (alg : KnownAlgo .async) (w : GraphInst) (m : ℕ)
    (hk : 0 < alg.k)
    (hcost : CostBound axes_async_whiteboards alg w m) :
    model_async_whiteboards.Solves alg w := by
  intro b hb
  exact ⟨hk, fun σ hσ => by
    obtain ⟨T, hs, _⟩ := hcost b hb σ hσ
    exact ⟨T, hs⟩⟩

/-- A uniform quadratic cost certificate for each degree class discharges the survey claim.
The hypothesis is discharged by the repaired protocol Ignorance-R with `C = 8`
(`IgnoranceRCoded.ignoranceRAlgo_cost`; the row is `GeneratedIgnoranceR.result_async_whiteboards`). -/
theorem result_of_degree_class_cost
    (h : ∃ C : ℕ, ∀ d : ℕ, ∃ alg : KnownAlgo .async,
      alg.k = d + 1 ∧ ∀ w : GraphInst, maxDegree .arbitrary w ≤ d →
        CostBound axes_async_whiteboards alg w (C * w.n ^ 2 + C)) :
    Claims.black_hole_search.obligation_Dobrev2006Searching_async_whiteboards_0
      model_async_whiteboards model_async_whiteboards_assumptions := by
  obtain ⟨C, h⟩ := h
  refine ⟨C, fun d ⟨w₀, hw₀⟩ => ?_⟩
  obtain ⟨alg, hk, hc⟩ := h d
  refine ⟨alg, ?_, ⟨w₀, ?_, hw₀⟩, ?_⟩
  · change alg.k ≤ d + 1
    omega
  · intro hbad
    exact nomatch hbad
  · intro w _ hw
    have hb := hc w hw
    refine ⟨solves_of_cost alg w _ (by omega) hb, ⟨_, hb⟩, ?_⟩
    exact cost_le axes_async_whiteboards alg w _ hb

end MobilityMatters.Survey.BlackHoleSearch.DegreeClassCost
