module

public import Mathlib.Logic.Function.Basic

@[expose] public section

/-!
# ASYNC square formation: moving one robot of a relabelled configuration (cleanup of task #7056)

If the robots of a configuration `x` are renamed by an injective map `σ`, then moving the robot with
the new name `j` is the same as moving the robot `σ j` of `x` and renaming afterwards. This is
Mathlib's `Function.update_comp_eq_of_injective`, read from right to left. The one proof here
replaces the copies `upd_comp` (AsyncSquareClass4), `upd_perm` (AsyncSquareClass7) and `relabel_upd`
(AsyncSquareNoStallLow), which stay as thin applications. No survey row is touched.

| Source | Lean name | Status |
| --- | --- | --- |
| (helper) one move and a relabelling commute | `ucf_update_relabel` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation

/-- Moving robot `j` of the relabelled configuration `x ∘ σ` to `q` gives the relabelling of `x`
with robot `σ j` moved to `q`. It holds for every injective relabelling `σ` and all positions. -/
theorem ucf_update_relabel {ι κ E : Type*} [DecidableEq ι] [DecidableEq κ] (x : κ → E) {σ : ι → κ}
    (hσ : Function.Injective σ) (j : ι) (q : E) :
    Function.update (x ∘ σ) j q = Function.update x (σ j) q ∘ σ :=
  (Function.update_comp_eq_of_injective x hσ j q).symm

end MobilityMatters.Survey.UniformCircleFormation
