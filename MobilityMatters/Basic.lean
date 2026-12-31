module

public import Mathlib.Tactic
public import Mathlib.Data.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-!
# Assumption axes

Mobility Matters organises every model by *assumption axes*. Each axis is a scale:
every value has a `level`; level 0 means nothing is assumed on that axis, each
higher level is a stronger assumption, and values on the same level are
alternatives that do not imply each other. Every axis has exactly one level-0 value.

This file makes that convention precise and proves that it is a partial order, so
that "an algorithm for a weaker setting works in every stronger one, and a lower
bound for a stronger setting holds in every weaker one" is a statement about an
order.

Each assumption in the atlas is tagged in the source with a comment
`-- atlas: <model>/<axis>/<value>` immediately before its Lean definition;
`scripts/catalogue.py` collects these tags into `ASSUMPTIONS.md`.
-/

namespace MobilityMatters

/-- An assumption axis: a finite type of values, each with a level. -/
class AtlasAxis (α : Type) where
  level : α → ℕ
  /-- The value that assumes nothing. -/
  none : α
  level_eq_zero_iff : ∀ a, level a = 0 ↔ a = none

namespace AtlasAxis

variable {α : Type} [AtlasAxis α]

/-- `AssumesLess a b`: setting `b` assumes at least as much as `a` on this axis.
This is the order the atlas uses to move results along the assumption tree. -/
def AssumesLess (a b : α) : Prop := a = b ∨ level a < level b

theorem assumesLess_refl (a : α) : AssumesLess a a := Or.inl rfl

theorem assumesLess_trans {a b c : α} (h₁ : AssumesLess a b) (h₂ : AssumesLess b c) :
    AssumesLess a c := by
  unfold AssumesLess at *
  rcases h₁ with rfl | h₁ <;> rcases h₂ with rfl | h₂
  · exact Or.inl rfl
  · exact Or.inr h₂
  · exact Or.inr h₁
  · exact Or.inr (h₁.trans h₂)

theorem assumesLess_antisymm {a b : α} (h₁ : AssumesLess a b) (h₂ : AssumesLess b a) :
    a = b := by
  unfold AssumesLess at *
  rcases h₁ with h₁ | h₁
  · exact h₁
  · rcases h₂ with h₂ | h₂
    · exact h₂.symm
    · exact absurd (h₁.trans h₂) (lt_irrefl _)

/-- The level-0 value assumes less than every value. -/
theorem none_assumesLess (a : α) : AssumesLess (none : α) a := by
  by_cases h : a = none
  · exact Or.inl h.symm
  · right
    rw [(level_eq_zero_iff (none : α)).2 rfl]
    exact Nat.pos_of_ne_zero (fun h' => h ((level_eq_zero_iff a).1 h'))

/-- The atlas order on an axis, as a partial order on a type synonym. -/
def Order (α : Type) := α

instance : PartialOrder (Order α) where
  le a b := AssumesLess (α := α) a b
  le_refl a := assumesLess_refl (α := α) a
  le_trans _ _ _ := assumesLess_trans (α := α)
  le_antisymm _ _ := assumesLess_antisymm (α := α)

/-- A *semantics* for an axis: each value is read as a property of an environment
(or of what an algorithm may use). It is *monotone* when every stronger value
implies every weaker one, which is exactly what licenses moving algorithms up
and lower bounds down the assumption tree. -/
def Monotone {E : Type*} (holds : α → E → Prop) : Prop :=
  ∀ a b, AssumesLess a b → ∀ e, holds b e → holds a e

/-- To check monotonicity it suffices to check it along `level` (equality is free). -/
theorem monotone_of_lt {E : Type*} {holds : α → E → Prop}
    (h : ∀ a b, level a < level b → ∀ e, holds b e → holds a e) : Monotone holds := by
  rintro a b (rfl | hab) e he
  · exact he
  · exact h a b hab e he

end AtlasAxis

end MobilityMatters
