module

public import Mathlib.Data.List.Rotate
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Shared rotation lemma for the period-3/4 uniform-circle-formation files

| Source | Lean name | Status |
| --- | --- | --- |
| cleanup #5026 (helper shared by `p3e_/p3s_/p4e_/p4s_rot_mod`) | `ucf_rot_mod` | PROVED |

If a list is fixed by the rotation by `d`, then rotating by `i` equals rotating by `i % d`.
Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

/-- If rotating the list `A` by `d` gives `A` back, then rotating by `i` equals rotating by `i % d`. -/
theorem ucf_rot_mod {A : List ℝ} {d : ℕ} (h : A.rotate d = A) (i : ℕ) :
    A.rotate i = A.rotate (i % d) := by
  have key : ∀ q r, A.rotate (d * q + r) = A.rotate r := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show d * (q + 1) + r = d + (d * q + r) by ring, ← List.rotate_rotate, h, ih]
  conv_lhs => rw [← Nat.div_add_mod i d]
  exact key _ _

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
