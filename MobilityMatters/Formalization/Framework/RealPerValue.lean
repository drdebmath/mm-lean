module

public import MobilityMatters.Formalization.Framework.Real

@[expose] public section

/-!
# A real lower bound for the algorithms of one slice of the instances (`RNeedsOn`) (task #61, step 2a, 16 Nov 2026)

New, additive module (APPROVAL #61, decision D2, 16 Nov 2026).  No field of `Model` changes and
no existing statement changes; the shared umbrella `Formalization/Framework.lean` does not import
this file (a generated claims file that uses the shape imports it directly).

`RNeedsAt M p D f` (`Framework/Real.lean`) asks every algorithm that meets the goal in **every**
admitted instance to come close to `f` inside each `p`-fibre.  When the measure of a strategy does
not depend on the instance (on the disk the evacuation time is the strategy's own `T`) and the
admitted instances of a team range over every value of a known parameter (the speed `v` of the
fast robot of [Lamprou2020Fast]), that hypothesis makes one algorithm handle every value at once,
and the bound only constrains its worst value: a statement weaker than the paper's bound for each
value.

`RNeedsOn M D f` asks the hypothesis only on the slice `D`: every algorithm that meets the goal in
every admitted instance **of `D`** has, for every admitted instance `w₀` of `D` and every `ε > 0`,
an admitted instance `w` of `D` whose real measure is at least `f w₀ - ε`.  With `D` the slice
"the known parameter has the value `V`", it is the lower bound for the algorithms that know `V`.
With `D` everywhere true it is `RNeedsAt` without parameter (`RNeedsOn.true_iff`).

| definition | meaning | status |
|---|---|---|
| `RNeedsOn` | lower bound (supremum reading) for the algorithms that solve the slice `D` | DEFINED |
| `RNeedsOn.true_iff` | `RNeedsOn M (fun _ => True) f ↔ RNeedsAt M (fun _ => ()) (fun _ => True) f` | PROVED |
-/

namespace MobilityMatters.Formalization

/-- **A real lower bound on the slice `D` of the instances** (task #61, D2), read as a
**supremum**: every algorithm that meets the goal in every admitted instance of `D` has, for every
admitted instance `w₀` of `D` and every `ε > 0`, an admitted instance `w` of `D` whose real
measure is at least `f w₀ - ε`.

The algorithms quantified over are those that solve the slice `D` only, not every instance: when
`D` fixes a known parameter of the instance (a speed, an arc distance), these are the strategies
that may use the parameter's value. -/
def RNeedsOn (M : Model) (D : M.World → Prop) (f : M.World → ℝ) : Prop :=
  ∀ alg : M.Algo, (∀ w : M.World, M.admits alg w → D w → M.Solves alg w) →
    ∀ w₀ : M.World, M.admits alg w₀ → D w₀ → ∀ ε > 0,
      ∃ w : M.World, M.admits alg w ∧ D w ∧ f w₀ - ε ≤ M.cost alg w

/-- **The bridge to `RNeedsAt`**: on the whole space of instances, `RNeedsOn` is `RNeedsAt` with
no parameter and the trivial domain. -/
theorem RNeedsOn.true_iff {M : Model} {f : M.World → ℝ} :
    RNeedsOn M (fun _ => True) f ↔ RNeedsAt M (fun _ => ()) (fun _ => True) f := by
  constructor
  · intro h alg hsol w₀ hw₀ _ ε hε
    obtain ⟨w, hw, -, hf⟩ := h alg (fun w hw _ => hsol w hw) w₀ hw₀ trivial ε hε
    exact ⟨w, hw, rfl, hf⟩
  · intro h alg hsol w₀ hw₀ _ ε hε
    obtain ⟨w, hw, -, hf⟩ := h alg (fun w hw => hsol w hw trivial) w₀ hw₀ trivial ε hε
    exact ⟨w, hw, trivial, hf⟩

end MobilityMatters.Formalization
