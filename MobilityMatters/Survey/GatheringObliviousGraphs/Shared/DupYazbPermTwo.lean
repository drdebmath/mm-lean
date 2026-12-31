module

public import Mathlib.Logic.Equiv.Basic

@[expose] public section

/-!
# Permutations of `Fin d` sending two and three distinct coordinates to prescribed distinct ones

Shared helper (hub task #6673).  The proofs of `perm_two` and `perm_three` were identical
in `HypercubeUPath3EndOutHighCStayYAZB.lean` (`yazb_perm_two`, `yazb_perm_three`) and
`HypercubeUPath3EndOutHighCStayYFZB.lean` (`yfzb_perm_two`, `yfzb_perm_three`), up to the
prefix; both files now keep thin private wrappers with their original statements.  No survey
claim.

| Lean name | Status |
| --- | --- |
| `perm_two` | PROVED |
| `perm_three` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared.DupYazbPermTwo

/-- If `hab : a ≠ b` and `hij : i ≠ j`, there is a permutation `π : Equiv.Perm (Fin d)` sending `a` to `i` and `b` to `j`. -/
theorem perm_two {d : ℕ} {a b i j : Fin d} (hab : a ≠ b) (hij : i ≠ j) :
    ∃ π : Equiv.Perm (Fin d), π a = i ∧ π b = j := by
  let s : Equiv.Perm (Fin d) := Equiv.swap a i
  let t : Equiv.Perm (Fin d) := Equiv.swap (s b) j
  have hs : s a = i := Equiv.swap_apply_left a i
  have hne : i ≠ s b := fun h => hab (s.injective (hs.trans h))
  refine ⟨s.trans t, ?_, Equiv.swap_apply_left (s b) j⟩
  change t (s a) = i
  rw [hs]
  exact Equiv.swap_apply_of_ne_of_ne hne hij

/-- If `hab : a ≠ b`, `hea : e ≠ a` and `heb : e ≠ b`, and the targets are pairwise distinct (`hij : i ≠ j`, `hil : i ≠ l`, `hjl : j ≠ l`), then there is a permutation `π : Equiv.Perm (Fin d)` sending `a` to `i`, `b` to `j` and `e` to `l`. -/
theorem perm_three {d : ℕ} {a b e i j l : Fin d}
    (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    ∃ π : Equiv.Perm (Fin d), π a = i ∧ π b = j ∧ π e = l := by
  obtain ⟨s, ha, hb⟩ := perm_two hab hij
  let t : Equiv.Perm (Fin d) := Equiv.swap (s e) l
  have hai : i ≠ s e := fun h => hea ((s.injective (ha.trans h)).symm)
  have hbj : j ≠ s e := fun h => heb ((s.injective (hb.trans h)).symm)
  refine ⟨s.trans t, ?_, ?_, Equiv.swap_apply_left (s e) l⟩
  · change t (s a) = i
    rw [ha]
    exact Equiv.swap_apply_of_ne_of_ne hai hil
  · change t (s b) = j
    rw [hb]
    exact Equiv.swap_apply_of_ne_of_ne hbj hjl

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared.DupYazbPermTwo
