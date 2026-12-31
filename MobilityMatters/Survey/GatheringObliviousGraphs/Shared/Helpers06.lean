module

public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fintype.Basic

@[expose] public section

/-!
# Shared helper lemmas for the hypercube three-node-path round-robin proofs (batch 06)

Small facts that the `HypercubeUPath3...` files of the gathering-oblivious-graphs family used to
prove again in every file: the coordinate flip `flipR` of a word in `Fin d → Bool`, permutations of
`Fin d` that send two (three) distinct coordinates to two (three) prescribed distinct coordinates,
and three small facts about `Bool`, `Fin 2`, `Fin 3` and the rotation of a three-robot
configuration.  Nothing here mentions a robot, a rule or a scheduler; the file imports only Mathlib
and no proof file.

| Lean name | Statement |
| --- | --- |
| `flipR` | the word `p` with the coordinate `i` flipped |
| `flipR_flipR` | flipping the same coordinate twice is the identity |
| `flipR_self` | `flipR p i i = !(p i)` |
| `flipR_of_ne` | `flipR p i j = p j` for `j ≠ i` |
| `bool_not_ne` | `(!v) ≠ v` |
| `exists_perm_two` | a permutation sending `a, b` to `i, j` when `a ≠ b`, `i ≠ j` |
| `exists_perm_three` | the same for three coordinates |
| `exists_fin3_eq_iff`, `exists_fin2_eq_iff` | membership in a configuration of three (two) values |
| `vecCons_rotate_apply` | value of the rotated configuration `![c 1, c 2, w]` |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06

/-- The word `p` with the coordinate `i` flipped. -/
def flipR {d : ℕ} (p : Fin d → Bool) (i : Fin d) : Fin d → Bool :=
  fun l => xor (p l) (decide (l = i))

/-- Flipping a coordinate changes its value. -/
theorem flipR_self {d : ℕ} (p : Fin d → Bool) (i : Fin d) : flipR p i i = !(p i) := by
  cases hp : p i <;> simp [flipR, hp]

/-- Flipping a coordinate leaves the other coordinates alone. -/
theorem flipR_of_ne {d : ℕ} (p : Fin d → Bool) {i j : Fin d} (h : j ≠ i) :
    flipR p i j = p j := by
  cases hp : p j <;> simp [flipR, h, hp]

/-- Flipping the same coordinate twice is the identity. -/
theorem flipR_flipR {d : ℕ} (p : Fin d → Bool) (i : Fin d) : flipR (flipR p i) i = p := by
  funext j
  by_cases hj : j = i
  · subst j
    rw [flipR_self, flipR_self]
    cases p i <;> rfl
  · rw [flipR_of_ne _ hj, flipR_of_ne _ hj]

/-- The negation of a boolean differs from it. -/
theorem bool_not_ne (v : Bool) : (!v) ≠ v := by
  cases v <;> decide

/-- A permutation of `Fin d` sending two distinct coordinates to two prescribed distinct ones. -/
theorem exists_perm_two {d : ℕ} {a b i j : Fin d} (hab : a ≠ b) (hij : i ≠ j) :
    ∃ π : Equiv.Perm (Fin d), π a = i ∧ π b = j := by
  let σ := Equiv.swap a i
  have ha : σ a = i := Equiv.swap_apply_left a i
  have hb : i ≠ σ b := by
    intro he
    exact hab (σ.injective (ha.trans he))
  refine ⟨σ.trans (Equiv.swap (σ b) j), ?_, ?_⟩
  · change Equiv.swap (σ b) j (σ a) = i
    rw [ha, Equiv.swap_apply_of_ne_of_ne hb hij]
  · exact Equiv.swap_apply_left (σ b) j

/-- A permutation of `Fin d` sending three distinct coordinates to three prescribed distinct ones. -/
theorem exists_perm_three {d : ℕ} {a b c i j k : Fin d}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∃ π : Equiv.Perm (Fin d), π a = i ∧ π b = j ∧ π c = k := by
  obtain ⟨σ, ha, hb⟩ := exists_perm_two hab hij
  have hi : i ≠ σ c := fun he => hac (σ.injective (ha.trans he))
  have hj : j ≠ σ c := fun he => hbc (σ.injective (hb.trans he))
  refine ⟨σ.trans (Equiv.swap (σ c) k), ?_, ?_, ?_⟩
  · change Equiv.swap (σ c) k (σ a) = i
    rw [ha, Equiv.swap_apply_of_ne_of_ne hi hik]
  · change Equiv.swap (σ c) k (σ b) = j
    rw [hb, Equiv.swap_apply_of_ne_of_ne hj hjk]
  · exact Equiv.swap_apply_left (σ c) k

/-- Membership in a configuration of three values. -/
theorem exists_fin3_eq_iff {α : Type*} (c : Fin 3 → α) (x : α) :
    (∃ i, c i = x) ↔ c 0 = x ∨ c 1 = x ∨ c 2 = x := by
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr hi)
  · rintro (h | h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩

/-- Membership in a configuration of two values. -/
theorem exists_fin2_eq_iff {α : Type*} (c : Fin 2 → α) (x : α) :
    (∃ i, c i = x) ↔ c 0 = x ∨ c 1 = x := by
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr hi
  · rintro (h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩

/-- The configuration `![c 1, c 2, w]` read at `j - (a + 1)`. -/
theorem vecCons_rotate_apply {α : Type*} (c : Fin 3 → α) (w : α) (a j : Fin 3) :
    (![c 1, c 2, w] : Fin 3 → α) (j - (a + 1)) =
      if j = a then w else c (j - a) := by
  fin_cases a <;> fin_cases j <;> rfl

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06
