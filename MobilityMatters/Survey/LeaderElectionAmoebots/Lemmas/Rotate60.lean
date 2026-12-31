module

public import MobilityMatters.Assemble.Matter.BazziStationaryRuntime
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-!
# Rotations of the triangular lattice by sixty-degree turns (hub task #6343)

Shared facts about `Bazzi.rotate60` and the rotation `rot r` by `r : ZMod 6` turns, moved out of
`Rows/StationaryChiralityBazzi.lean` (#6296).

| Source | Lean | Status |
| --- | --- | --- |
| six turns are the identity | `rotate60_six` | PROVED |
| the number of turns matters only modulo six | `rotate60_mod` | PROVED |
| `rot r` is additive, turns directions, composes and is injective | `rot_add`, `rot_dir`, `rot_rot`, `rot_zero`, `rot_inj`, `rot_sub` | PROVED |
-/

namespace MobilityMatters.Survey.LeaderElectionAmoebots.Lemmas.Rotate60

open MobilityMatters.Matter
open MobilityMatters.Assemble.Matter.BazziStationaryRuntime
open MobilityMatters.Survey.LeaderElectionAmoebots.VariantGoals

/-- Six sixty-degree turns `Bazzi.rotate60^[6]` fix every node `x`. -/
theorem rotate60_six (x : Node) : Bazzi.rotate60^[6] x = x := by
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, Bazzi.rotate60]
  ext <;> simp

/-- For `n` turns of `Bazzi.rotate60` only `n % 6` matters: `Bazzi.rotate60^[n % 6] x = Bazzi.rotate60^[n] x`. -/
theorem rotate60_mod (n : ℕ) (x : Node) :
    Bazzi.rotate60^[n % 6] x = Bazzi.rotate60^[n] x := by
  have h : Bazzi.rotate60^[6] = id := funext rotate60_six
  conv_rhs => rw [← Nat.mod_add_div n 6, Function.iterate_add_apply, Function.iterate_mul, h,
    Function.iterate_id]
  rfl

/-- Rotation by `r` sixty-degree turns about the origin. -/
def rot (r : ZMod 6) (x : Node) : Node := Bazzi.rotate60^[r.val] x

/-- Rotation `rot r` is additive: `rot r (x + y) = rot r x + rot r y`. -/
theorem rot_add (r : ZMod 6) (x y : Node) : rot r (x + y) = rot r x + rot r y :=
  iterate_rotate60_add _ _ _

/-- Rotation by `r` turns the direction vector `dirVec d` into `dirVec (d + r)`. -/
theorem rot_dir (r d : ZMod 6) : rot r (dirVec d) = dirVec (d + r) := by
  unfold rot; rw [iterate_rotate60_dirVec, ZMod.natCast_zmod_val]

/-- Rotating by `b` and then by `a` is the same as rotating by `a + b`. -/
theorem rot_rot (a b : ZMod 6) (x : Node) : rot a (rot b x) = rot (a + b) x := by
  unfold rot
  rw [← Function.iterate_add_apply, ZMod.val_add, rotate60_mod]

/-- The rotation by `0` turns is the identity: `rot 0 x = x`. -/
theorem rot_zero (x : Node) : rot 0 x = x := rfl

/-- Rotation `rot r` is injective: from `rot r x = rot r y` conclude `x = y`. -/
theorem rot_inj (r : ZMod 6) {x y : Node} (h : rot r x = rot r y) : x = y := by
  have := congrArg (rot (-r)) h
  rwa [rot_rot, rot_rot, neg_add_cancel, rot_zero, rot_zero] at this

/-- Rotation `rot r` commutes with subtraction: `rot r (x - y) = rot r x - rot r y`. -/
theorem rot_sub (r : ZMod 6) (x y : Node) : rot r (x - y) = rot r x - rot r y := by
  rw [eq_sub_iff_add_eq, ← rot_add, sub_add_cancel]

end MobilityMatters.Survey.LeaderElectionAmoebots.Lemmas.Rotate60
