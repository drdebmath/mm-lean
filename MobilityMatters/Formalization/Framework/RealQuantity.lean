module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# A model with one named real quantity of its instances (task #60, step 2a, 16 Nov 2026)

New, additive module (APPROVAL #60 (1/2), decision D1, 16 Nov 2026), parallel to
`Framework/NatQuantity.lean` (`Model.WithNat`).  Some bounds of the survey are written in a real
parameter of the instance that the abstract `Model` does not carry: the ratio `ϑ` between the
upper and the lower end of the announced edge weights of `online-exploration/estimates`
([Gehnen2025Graph], where it is called `α`).  `Model.WithReal name` is a model together with such
a quantity `q`, named by the string `name` so that two different quantities are two different
types and cannot be confused.

* No field of `Model` changes: `Model.WithReal` *extends* `Model`, and `M.toModel` is the model
  the existing shapes (`RNeedsAt`, `RClaimAt`, …) read.  `Framework/Core.lean` (and its
  `RealParam`) is not touched, so no existing model or statement changes.
* `q` has **no default**: a model that has the quantity must say what it is, so there is no junk
  value (in contrast with the defaulted field `realParam` of `Model`).
* A statement that needs the quantity takes `(M : Model.WithReal "<name>")` in place of
  `(M : Model)`; the concrete models are in the family's `Survey/` files
  (`Survey/OnlineExploration/EstimateModels.lean`).

| declaration | meaning | status |
|---|---|---|
| `Model.WithReal name` | a model with a real quantity `q : World → ℝ` called `name` | DEFINED |
-/

namespace MobilityMatters.Formalization

/-- **A model with a named real quantity of its instances** (task #60, APPROVAL #60 D1): the
model `toModel` and the value `q w` of the real quantity called `name` on each instance `w`.  The
field `q` has no default; the string `name` only distinguishes quantities at the type level. -/
structure Model.WithReal (name : String) extends Model where
  /-- the value of the real quantity `name` on the instance -/
  q : World → ℝ

end MobilityMatters.Formalization
