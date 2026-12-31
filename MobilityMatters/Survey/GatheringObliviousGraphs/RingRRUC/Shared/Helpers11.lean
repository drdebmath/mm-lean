module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common

@[expose] public section

/-!
# Shared helpers for oblivious gathering on rings without multiplicity detection (batch 11)

Moved here from the proof files of the family (hub task 4631), one declaration per statement.

* Views without multiplicity detection: a node is seen as `0` or `1` (`cap_none_eq`), it is empty
  exactly when no robot stands on it (`count_eq_zero_iff`), so the view is the indicator of the
  occupied nodes read in the robot's frame (`view_eq_ite_of_iff`).
* One move: a moving robot can be oriented to either neighbour (`exists_orient_add_delta_eq`); the
  occupied nodes after one robot is moved (`exists_update_eq_iff`); `2 ≠ 0` on a ring of at least
  three nodes (`two_ne_zero_of_three_le`).
* Partial rules of the checked certificates (`RingRRFive`, `FullFive`, `FullSmall`): `PR`,
  `Consistent`, `Consistent.nil`, `Consistent.cons`.

| Source | Lean name | Status |
| --- | --- | --- |
| helpers of [Navarra2025Oblivious] Theorems III.2, III.3, Lemmas III.2, III.3, p.3-6 | `cap_none_eq`, `count_eq_zero_iff`, `view_eq_ite_of_iff`, `exists_orient_add_delta_eq`, `exists_update_eq_iff`, `two_ne_zero_of_three_le`, `Consistent.nil`, `Consistent.cons` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-! ## Views without multiplicity detection -/

/-- A node is empty exactly when no robot stands on it. -/
theorem count_eq_zero_iff {n k : ℕ} (c : Fin k → ZMod n) (x : ZMod n) :
    count c x = 0 ↔ ∀ j, c j ≠ x := by
  simp [count, Finset.card_eq_zero, Finset.filter_eq_empty_iff]

/-- Without multiplicity detection a node is seen as empty (`0`) or occupied (`1`). -/
theorem cap_none_eq (m : ℕ) : cap .none m = if m = 0 then 0 else 1 := by
  cases m <;> simp [cap]

/-- Without multiplicity detection the view is the indicator of `V`, when `V` holds at the frame
nodes that are occupied. -/
theorem view_eq_ite_of_iff {n k : ℕ} (c : Fin k → ZMod n) (p : ZMod n) (o : Bool)
    (V : ZMod n → Prop) [DecidablePred V] (hV : ∀ z, (∃ l, c l = p + sign o * z) ↔ V z) :
    view .none c p o = fun z => if V z then 1 else 0 := by
  funext z
  simp only [view, cap_none_eq, count_eq_zero_iff]
  by_cases h : V z
  · rw [ite_eq_left h, ite_eq_right]
    obtain ⟨l, hl⟩ := (hV z).2 h
    exact fun hh => hh l hl
  · rw [ite_eq_right h, ite_eq_left]
    intro l hl
    exact h ((hV z).1 ⟨l, hl⟩)

/-! ## One move -/

/-- On a ring of at least three nodes, `2 ≠ 0`. -/
theorem two_ne_zero_of_three_le {n : ℕ} (hn : 3 ≤ n) : (2 : ZMod n) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod n) = 0 := by rw [Nat.cast_ofNat]; exact h
  have := Nat.le_of_dvd (by norm_num) ((CharP.cast_eq_zero_iff (ZMod n) n 2).mp h')
  omega

/-- The adversary can orient a robot whose answer is a move so that it steps to either neighbour. -/
theorem exists_orient_add_delta_eq {n : ℕ} (m : Move) (hm : m ≠ .stay) (p y : ZMod n)
    (hy : y = p - 1 ∨ y = p + 1) : ∃ o : Bool, p + sign o * (m.delta : ZMod n) = y := by
  cases m with
  | stay => exact absurd rfl hm
  | fwd =>
    rcases hy with rfl | rfl
    · exact ⟨false, by show p + -1 * 1 = p - 1; ring⟩
    · exact ⟨true, by show p + 1 * 1 = p + 1; ring⟩
  | bwd =>
    rcases hy with rfl | rfl
    · exact ⟨true, by show p + 1 * -1 = p - 1; ring⟩
    · exact ⟨false, by show p + -1 * -1 = p + 1; ring⟩

/-- The occupied nodes after robot `r` is moved to `y`: `y` and the nodes of the other robots. -/
theorem exists_update_eq_iff {n k : ℕ} (c : Fin k → ZMod n) (r : Fin k) (y z : ZMod n) :
    (∃ l, Function.update c r y l = z) ↔ (z = y ∨ ∃ l, l ≠ r ∧ c l = z) := by
  constructor
  · rintro ⟨l, hl⟩
    by_cases h : l = r
    · subst h
      rw [Function.update_self] at hl
      exact Or.inl hl.symm
    · rw [Function.update_of_ne h] at hl
      exact Or.inr ⟨l, h, hl⟩
  · rintro (h | ⟨l, h, hl⟩)
    · exact ⟨r, by rw [Function.update_self, h]⟩
    · exact ⟨l, by rw [Function.update_of_ne h, hl]⟩

/-! ## Partial rules on view patterns -/

/-- A partial rule: answers at some patterns (the first entry counts). -/
abbrev PR := List (ℕ × Move)

/-- The rule agrees with the partial rule. -/
def Consistent (R : ℕ → Move) (P : PR) : Prop := ∀ v m, P.lookup v = some m → R v = m

/-- Every rule agrees with the empty partial rule. -/
theorem Consistent.nil (R : ℕ → Move) : Consistent R [] := fun _ _ h => by simp at h

/-- Recording one more answer of the rule keeps the partial rule consistent with it. -/
theorem Consistent.cons {R : ℕ → Move} {P : PR} (h : Consistent R P) (v : ℕ) :
    Consistent R ((v, R v) :: P) := by
  intro w m hw
  by_cases hv : w = v
  · subst hv; simp [List.lookup] at hw; exact hw
  · have : (w == v) = false := by simpa using hv
    simp only [List.lookup, this] at hw
    exact h w m hw

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
