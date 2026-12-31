module

public import Mathlib.Data.List.Rotate
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Insert
public import MobilityMatters.Survey.UniformCircleFormation.Shared.P4eRotMod
public import MobilityMatters.Survey.UniformCircleFormation.Shared.P4eRotCancel

@[expose] public section

/-!
# Shared rotation lemma for the period-3 uniform-circle-formation files

| Source | Lean name | Status |
| --- | --- | --- |
| cleanup #6667 (helper shared by `p3e_rot3` and `p3s_rot3`) | `ucf_rot3` | PROVED |

If every rotation of a list `A` lies in a set `I` of three lists and every list of `I` is a rotation
of `A`, then the rotation by 3 fixes `A` and the rotations by 1 and 2 do not.
Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical

noncomputable section

/-- If every rotation of `A` lies in a set `I` of three lists and every list of `I` is a rotation
of `A`, then the rotation by 3 fixes `A` and the rotations by 1 and 2 do not. -/
theorem ucf_rot3 {A : List ℝ} {I : Finset (List ℝ)} (hcard : I.card = 3)
    (hmem : ∀ i, A.rotate i ∈ I) (hsub : ∀ L ∈ I, ∃ i, L = A.rotate i) :
    A.rotate 3 = A ∧ A.rotate 1 ≠ A ∧ A.rotate 2 ≠ A := by
  have h1 : A.rotate 1 ≠ A := by
    intro h
    have hs : I ⊆ {A} := by
      intro L hL
      obtain ⟨i, rfl⟩ := hsub L hL
      rw [ucf_rot_mod h i, Nat.mod_one, List.rotate_zero]
      exact Finset.mem_singleton_self _
    have := Finset.card_le_card hs
    rw [hcard, Finset.card_singleton] at this
    omega
  have h2 : A.rotate 2 ≠ A := by
    intro h
    have hs : I ⊆ {A, A.rotate 1} := by
      intro L hL
      obtain ⟨i, rfl⟩ := hsub L hL
      rw [ucf_rot_mod h i]
      rcases Nat.mod_two_eq_zero_or_one i with h0 | h0 <;> rw [h0] <;> simp
    have := (Finset.card_le_card hs).trans Finset.card_le_two
    omega
  refine ⟨?_, h1, h2⟩
  by_contra h3
  have h12 : A.rotate 1 ≠ A.rotate 2 := fun h => h1 (ucf_rot_cancel (by norm_num) h)
  have h13 : A.rotate 1 ≠ A.rotate 3 := fun h => h2 (ucf_rot_cancel (by norm_num) h)
  have h23 : A.rotate 2 ≠ A.rotate 3 := fun h => h1 (ucf_rot_cancel (by norm_num) h)
  have hA : A ∉ ({A.rotate 1, A.rotate 2, A.rotate 3} : Finset (List ℝ)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => h1 h.symm, fun h => h2 h.symm, fun h => h3 h.symm⟩
  have hB : A.rotate 1 ∉ ({A.rotate 2, A.rotate 3} : Finset (List ℝ)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨h12, h13⟩
  have h4 : ({A, A.rotate 1, A.rotate 2, A.rotate 3} : Finset (List ℝ)).card = 4 := by
    rw [Finset.card_insert_of_notMem hA, Finset.card_insert_of_notMem hB, Finset.card_pair h23]
  have hs : ({A, A.rotate 1, A.rotate 2, A.rotate 3} : Finset (List ℝ)) ⊆ I := by
    intro L hL
    simp only [Finset.mem_insert, Finset.mem_singleton] at hL
    rcases hL with h | h | h | h <;> rw [h]
    · simpa using hmem 0
    · exact hmem 1
    · exact hmem 2
    · exact hmem 3
  have := Finset.card_le_card hs
  omega

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
