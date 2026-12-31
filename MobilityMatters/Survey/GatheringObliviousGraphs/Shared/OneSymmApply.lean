module

public import Mathlib.Algebra.Group.End

@[expose] public section

/-!
# The inverse of the identity permutation acts as the identity

Shared helper factored out of seven `HypercubeUPath3Claw*` files, each of which proved the same
fact by `rfl`.

| Source | Lean name | Status |
| --- | --- | --- |
| helper (no paper statement) | `OneSymmApply.one_symm_apply` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.OneSymmApply

/-- The inverse of the identity permutation acts as the identity (by `rfl`). -/
theorem one_symm_apply {d : ℕ} (l : Fin d) : (Equiv.symm (1 : Equiv.Perm (Fin d))) l = l := rfl

end MobilityMatters.Survey.GatheringObliviousGraphs.OneSymmApply
