module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The temporal budget of an instance (task #63, step 2a, 16 Nov 2026)

NOT GENERATED. New, additive module (APPROVAL #63, D4), in the pattern of `GraphQuantities`
(task #49, D1). The abstract `Model` knows the size, the number of edges, the degree and the
diameter of an instance; the bounds of [Gotoh2021Dynamic] on the variant `dynamic-exploration/
temporal` are stated in the **evanescence** `η` of the class `H(η)` (§3.1, p. 5).
`TemporalQuantities M` carries it beside the model, not inside it: no field of `Model` changes.

A generated row that needs it takes an extra explicit argument `(Q : TemporalQuantities M)`; the
tracker instantiates it with the genuine value `TemporalBudget.temporalQuantities` (the
adversary's budget of the instance, which is at least `η(G)` of every run the instance admits).
A free `Q` can make a row vacuous, so the tracker rows pin it.

| quantity | meaning | status |
|---|---|---|
| `evanescence` | the budget `η` of transient edges of the instance | DEFINED |
-/

namespace MobilityMatters.Formalization

/-- **The temporal budget of an instance** (task #63, APPROVAL D4): the evanescence `η` the
adversary's temporal graphs may reach on the instance ([Gotoh2021Dynamic] §3.1, p. 5). -/
structure TemporalQuantities (M : Model) where
  /-- the budget `η` of transient edges of the instance -/
  evanescence : M.World → ℕ

end MobilityMatters.Formalization
