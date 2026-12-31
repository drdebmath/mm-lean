module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Algebra.Group.Fin.Basic

@[expose] public section

/-!
# Round-robin activation index modulo three

Shared helper of the `HypercubeUPath3EndOutHighCOutTFQStayROutZ*` files: the robot activated in
round `t` of a three-robot round-robin order is `t % 3`, so the next round activates its successor.
The files define `zfAct` locally; they specialise `act_succ_of_val` to it.

| Source | Lean name | Status |
| --- | --- | --- |
| helper, no survey claim | `act_succ_of_val` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared.ZfActSucc

/-- An activation index `f : ℕ → Fin 3` with `f t = t % 3` satisfies `f (t + 1) = f t + 1`. -/
theorem act_succ_of_val (f : ℕ → Fin 3) (hf : ∀ t, (f t).val = t % 3) (t : ℕ) :
    f (t + 1) = f t + 1 := by
  apply Fin.ext
  rw [hf (t + 1), Fin.val_add, hf t]
  change (t + 1) % 3 = (t % 3 + 1 % 3) % 3
  omega

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared.ZfActSucc
