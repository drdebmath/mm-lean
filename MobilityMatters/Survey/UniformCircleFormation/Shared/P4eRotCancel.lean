module

public import Mathlib.Data.List.Rotate
public import Mathlib.Data.Real.Basic

@[expose] public section

/-!
# Shared rotation-cancellation lemma for the period-3/4 uniform-circle-formation files

| Source | Lean name | Status |
| --- | --- | --- |
| cleanup #5038 (helper shared by `p3e_/p3s_/p4e_/p4s_rot_cancel`) | `ucf_rot_cancel` | PROVED |

If two rotations `A.rotate i` and `A.rotate j` of a list with `i ≤ j` agree, then the rotation by
`j - i` fixes the list. Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

/-- If two rotations `A.rotate i` and `A.rotate j` of a list with `i ≤ j` agree, then `A` is fixed by the rotation by `j - i`. -/
theorem ucf_rot_cancel {A : List ℝ} {i j : ℕ} (hij : i ≤ j) (h : A.rotate i = A.rotate j) :
    A.rotate (j - i) = A := by
  have e : A.rotate j = (A.rotate (j - i)).rotate i := by
    rw [List.rotate_rotate, Nat.sub_add_cancel hij]
  rw [e] at h
  exact (List.rotate_eq_rotate.1 h).symm

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
