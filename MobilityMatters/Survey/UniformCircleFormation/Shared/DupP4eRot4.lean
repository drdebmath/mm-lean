module

public import Mathlib.Data.List.Rotate
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Finset.Card
public import MobilityMatters.Survey.UniformCircleFormation.Shared.P4eRotMod
public import MobilityMatters.Survey.UniformCircleFormation.Shared.P4eRotCancel

@[expose] public section

/-!
# Shared period-4 rotation lemma for the uniform-circle-formation files

| Source | Lean name | Status |
| --- | --- | --- |
| cleanup #6665 (helper shared by `p4e_rot4`, `p4s_rot4`) | `ucf_rot4` | PROVED |

If the rotations of `A` take exactly the four values of a finset `I`, then `A` is fixed by the
rotation by 4 and not by the rotations by 1, 2 or 3. Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

/-- If the rotations of `A` take exactly the four values of `I`, then `A` is fixed by the rotation
by 4 and not by the rotations by 1, 2 or 3. -/
theorem ucf_rot4 {A : List ℝ} {I : Finset (List ℝ)} (hcard : I.card = 4)
    (hmem : ∀ i, A.rotate i ∈ I) (hsub : ∀ L ∈ I, ∃ i, L = A.rotate i) :
    A.rotate 4 = A ∧ A.rotate 1 ≠ A ∧ A.rotate 2 ≠ A ∧ A.rotate 3 ≠ A := by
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
  have h3 : A.rotate 3 ≠ A := by
    intro h
    have hs : I ⊆ {A, A.rotate 1, A.rotate 2} := by
      intro L hL
      obtain ⟨i, rfl⟩ := hsub L hL
      rw [ucf_rot_mod h i]
      have : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
      rcases this with h0 | h0 | h0 <;> rw [h0] <;> simp
    have := (Finset.card_le_card hs).trans Finset.card_le_three
    omega
  refine ⟨?_, h1, h2, h3⟩
  by_contra h4
  have h12 : A.rotate 1 ≠ A.rotate 2 := fun h => h1 (ucf_rot_cancel (by norm_num) h)
  have h13 : A.rotate 1 ≠ A.rotate 3 := fun h => h2 (ucf_rot_cancel (by norm_num) h)
  have h14 : A.rotate 1 ≠ A.rotate 4 := fun h => h3 (ucf_rot_cancel (by norm_num) h)
  have h23 : A.rotate 2 ≠ A.rotate 3 := fun h => h1 (ucf_rot_cancel (by norm_num) h)
  have h24 : A.rotate 2 ≠ A.rotate 4 := fun h => h2 (ucf_rot_cancel (by norm_num) h)
  have h34 : A.rotate 3 ≠ A.rotate 4 := fun h => h1 (ucf_rot_cancel (by norm_num) h)
  have hA : A ∉ ({A.rotate 1, A.rotate 2, A.rotate 3, A.rotate 4} : Finset (List ℝ)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => h1 h.symm, fun h => h2 h.symm, fun h => h3 h.symm, fun h => h4 h.symm⟩
  have hB : A.rotate 1 ∉ ({A.rotate 2, A.rotate 3, A.rotate 4} : Finset (List ℝ)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨h12, h13, h14⟩
  have hC : A.rotate 2 ∉ ({A.rotate 3, A.rotate 4} : Finset (List ℝ)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨h23, h24⟩
  have h5 : ({A, A.rotate 1, A.rotate 2, A.rotate 3, A.rotate 4} : Finset (List ℝ)).card = 5 := by
    rw [Finset.card_insert_of_notMem hA, Finset.card_insert_of_notMem hB,
      Finset.card_insert_of_notMem hC, Finset.card_pair h34]
  have hs : ({A, A.rotate 1, A.rotate 2, A.rotate 3, A.rotate 4} : Finset (List ℝ)) ⊆ I := by
    intro L hL
    simp only [Finset.mem_insert, Finset.mem_singleton] at hL
    rcases hL with h | h | h | h | h <;> rw [h]
    · simpa using hmem 0
    · exact hmem 1
    · exact hmem 2
    · exact hmem 3
    · exact hmem 4
  have := Finset.card_le_card hs
  omega

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
