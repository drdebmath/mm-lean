module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# A strategy that beats a named value on some instance (`RBeatsAt`) (task #57, step 2a, 16 Nov 2026)

New, additive module (APPROVAL #57, decision D1, 15 Nov 2026).  The existing real shapes
(`Framework/Real.lean`) are universal: `RClaimAt` asks one algorithm to meet a bound on **every**
admitted instance of a domain, and `RNeedsAt` asks **every** algorithm to come close to a bound.
A counterexample to the optimality of a named strategy -- "there are settings in which some
strategy does strictly better than the partition" (Kawamura2015Fence, Theorem 1, p. 2) -- is an
**existential** statement with a **strict** inequality, and neither shape expresses it.

`RBeatsAt M D f` says: some algorithm and some instance of the domain `D` that the algorithm
admits are such that the algorithm meets the goal on the instance with a real measure **strictly
below** `f w`, the value of the named strategy on that instance.

No field of `Model` changes and no existing statement changes.

| definition | meaning | status |
|---|---|---|
| `RBeatsAt` | some admitted instance of `D` on which an algorithm meets the goal with real measure `< f w` | DEFINED |
-/

namespace MobilityMatters.Formalization

/-- **Some algorithm beats the value `f` on some instance of the domain `D`** (task #57, D1):
there are an algorithm `alg` and an instance `w` with `M.admits alg w` and `D w`, on which `alg`
meets the goal (`M.Solves alg w`) with a real measure strictly smaller than `f w`.

This is the shape of a survey entry "the strategy whose value is `f` is not optimal": a witness
instance on which some algorithm does strictly better.  The witness is existential; the shape
does not pin it beyond the domain `D`. -/
def RBeatsAt (M : Model) (D : M.World → Prop) (f : M.World → ℝ) : Prop :=
  ∃ alg : M.Algo, ∃ w : M.World, M.admits alg w ∧ D w ∧ M.Solves alg w ∧ M.cost alg w < f w

end MobilityMatters.Formalization
