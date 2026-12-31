module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# Models with an initial Euclidean diameter `Δ₀` (task #45, step 2a, 15 Nov 2026)

NOT GENERATED. Some time bounds of the survey are written in the **initial Euclidean diameter**
`Δ₀` of the configuration of the robots: the greatest distance between two robots at the start
([Poudel2021TimeOptimal] p.2, `D_E`; [Castenow2022Unifying] §2 p.23:6, `Δ := diam(0)`). It is a
real number, and it is not the graph diameter `Model.diameter` (for robots with limited
visibility the hop diameter of the visibility graph can be `Θ(Δ₀²)`, [Poudel2021TimeOptimal]
p.2).

The quantity reaches a statement through the **extension** `ModelWithDelta0` of `Model` (field
`delta0`), not through a new field or a new `RealParam` constructor of `Model`: no existing
declaration of `Framework/Core.lean` changes (coordinator approval of task #45, D5). The bounds
use the rounding up `⌈Δ₀⌉₊` (approved), so that they are bounds on natural numbers like the
other time bounds.

| item | Lean | status |
|---|---|---|
| extension | `ModelWithDelta0` | DEFINED |
| rounded quantity | `ModelWithDelta0.D` | DEFINED |
| non-vacuity shape | `ModelWithDelta0.Delta0Unbounded` | DEFINED |
| non-vacuity shape on a class of instances | `ModelWithDelta0.Delta0UnboundedOn` | DEFINED |
-/

namespace MobilityMatters.Formalization

/-- **A model with an initial Euclidean diameter**: a model of the framework, and for every
instance the greatest Euclidean distance `Δ₀` between two robots of its initial configuration. -/
structure ModelWithDelta0 extends Model where
  /-- the initial Euclidean diameter `Δ₀` of the instance -/
  delta0 : World → ℝ

/-- `Δ₀` rounded up to a natural number: the `D` of the statements, `⌈Δ₀⌉₊`. -/
noncomputable def ModelWithDelta0.D (M : ModelWithDelta0) (w : M.World) : ℕ := ⌈M.delta0 w⌉₊

/-- **`Δ₀` is unbounded on the instances every algorithm admits**: the non-vacuity condition of a
bound written in `Δ₀` (a bound in a quantity that stays bounded says nothing asymptotically). -/
def ModelWithDelta0.Delta0Unbounded (M : ModelWithDelta0) : Prop :=
  ∀ alg : M.Algo, ∀ N : ℝ, ∃ w, M.admits alg w ∧ N ≤ M.delta0 w

/-- **`Δ₀` is unbounded on the instances of the class `P` every algorithm admits** (task #45,
correction of 16 Nov 2026): the non-vacuity condition of a bound written in `Δ₀` and stated on the
class `P` of instances (`NeedsOmegaTimeT … P`, `ThetaBoundTimeTOn … P …`); it also shows that the
class is inhabited. -/
def ModelWithDelta0.Delta0UnboundedOn (M : ModelWithDelta0) (P : M.World → Prop) : Prop :=
  ∀ alg : M.Algo, ∀ N : ℝ, ∃ w, M.admits alg w ∧ P w ∧ N ≤ M.delta0 w

end MobilityMatters.Formalization
