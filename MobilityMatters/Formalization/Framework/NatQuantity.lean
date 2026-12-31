module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# A model with one named natural quantity of its instances (task #52, step 2a, 16 Nov 2026)

New, additive module (APPROVAL #52, decision Q1, design A′, 15 Nov 2026; shared with task #48,
which imports it unchanged).  Some lower bounds of the survey are stated in a quantity of the
instance that the abstract `Model` does not carry (the edge volume `e(d)` of the ball of radius
`d` around the source, for `treasure-hunt/labelled`).  `Model.WithNat name` is a model together
with such a quantity `q`, named by the string `name` so that two different quantities are two
different types and cannot be confused.

* No field of `Model` changes: `Model.WithNat` *extends* `Model`, and `M.toModel` is the model the
  existing shapes (`NeedsOmegaTimeT`, …) read.  Every existing model and statement stays as it is.
* `q` has **no default**: a model that has the quantity must say what it is, so there is no junk
  value (in contrast with the defaulted fields `startDistance`, `knownBound` of `Model`).
* A generated obligation that needs the quantity takes `(M : Model.WithNat "<name>")` in place of
  `(M : Model)`; the concrete model is `{ model_<v> with q := … }`, defined in the family's
  `Survey/` files.

| declaration | meaning | status |
|---|---|---|
| `Model.WithNat name` | a model with a natural quantity `q : World → ℕ` called `name` | DEFINED |
-/

namespace MobilityMatters.Formalization

/-- **A model with a named natural quantity of its instances** (task #52, APPROVAL Q1): the
model `toModel` and the value `q w` of the quantity called `name` on each instance `w`.  The field
`q` has no default; the string `name` only distinguishes quantities at the type level. -/
structure Model.WithNat (name : String) extends Model where
  /-- the value of the quantity `name` on the instance -/
  q : World → ℕ

end MobilityMatters.Formalization
