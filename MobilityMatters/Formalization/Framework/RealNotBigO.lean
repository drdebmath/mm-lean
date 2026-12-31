module

public import MobilityMatters.Formalization.Framework.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

/-!
# Negated asymptotic `O` bounds on a real measure (`RNotBigOAt`) (task #65, step 2a, 16 Nov 2026)

NOT GENERATED. Some lower bounds of the survey are not values but **negated asymptotic `O`
bounds**: "no strategy has a measure in `O(g(x))`", where `x` is a real quantity of the instance
that is unbounded (for [Coleman2024Linear] Theorem 1, p.5, the evasiveness `1/(1-u)` of a target
of speed `u`, which tends to `+∞` as `u → 1⁻`). No existing shape says this: `RNeedsAt`
(`Framework/Real.lean`) is a lower bound by a value at each parameter, not an asymptotic one.

The shape is additive (coordinator approval of task #65, notes of 16 Nov 2026): it is a new small
module and no declaration of `Framework/Core.lean` or `Framework/Real.lean` changes. It is not
imported by the umbrella `Framework.lean`; a claims file that uses it imports it directly.

| item | Lean | status |
|---|---|---|
| shape | `RNotBigOAt` | DEFINED |
-/

namespace MobilityMatters.Formalization

/-- **A negated asymptotic `O` lower bound on a real measure, for each value of the fixed
parameters** (task #65, 16 Nov 2026): every algorithm that meets the goal in every admitted
instance has, for every admitted instance `w₀` of the domain `D`, a real measure that is **not**
`O(g(x))` as `x → +∞` on the admitted instances of `D` with the parameters of `w₀`
(`p w = p w₀`): there are no constants `C` and `X₀` such that `cost alg w ≤ C * g (x w)` on every
such instance `w` with `X₀ ≤ x w`.

`p` is the tuple of the parameters that are fixed (and that the algorithm may know), `x` the
real quantity that tends to `+∞`, and the adversary chooses everything else of the instance
inside the fibre `p w = p w₀` (for the moving target: the side). Fixing `p` per value is
stronger than a statement uniform in `p` (a uniform `O` bound gives one for each fibre), never
weaker. The reading of `O(g)` is the paper's: "there are `a > 0` and `c₁` with `measure ≤ a·g(x)`
for all `x ≥ c₁`" ([Coleman2024Linear] (2.1), p.6); the sign of `C` is not restricted, which only
makes the negated statement stronger. -/
def RNotBigOAt {ι : Type} (M : Model) (p : M.World → ι) (x : M.World → ℝ)
    (D : M.World → Prop) (g : ℝ → ℝ) : Prop :=
  ∀ alg : M.Algo, (∀ w : M.World, M.admits alg w → M.Solves alg w) →
    ∀ w₀ : M.World, M.admits alg w₀ → D w₀ →
      ¬ ∃ C X₀ : ℝ, ∀ w : M.World, M.admits alg w → D w → p w = p w₀ → X₀ ≤ x w →
        M.cost alg w ≤ C * g (x w)

end MobilityMatters.Formalization
