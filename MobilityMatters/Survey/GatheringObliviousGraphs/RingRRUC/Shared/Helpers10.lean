module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common

@[expose] public section

/-!
# Shared helpers of the 5-ring tower start proofs (RingRRUC)

One copy of the helper statements that the `FiveTower*` case files used to prove separately.
Without multiplicity detection the view is the indicator of the occupied nodes
(`tower5_view_indicator`), which gives the destination of a robot from a view (`tower5_dest_of`,
`tower5_stay_of`); `tower5_f_*` are finite facts on the ring of five nodes; `tower5_exists_flag`
turns a proposition into a Boolean flag.

| source | Lean | status |
|---|---|---|
| helper of [Navarra2025Oblivious] Theorem III.3, p.5 | `tower5_view_indicator`, `tower5_dest_of`, `tower5_stay_of` | PROVED |
| finite facts on the 5-ring | `tower5_f_v1`, `tower5_f_ne`, `tower5_f_dest`, `tower5_f_Tat`, `tower5_exists_flag` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- Without multiplicity detection the view is the indicator of the occupied nodes. -/
theorem tower5_view_indicator {n k : ℕ} (c : Fin k → ZMod n) (P : ZMod n → Prop)
    [DecidablePred P] (hP : ∀ x, P x ↔ ∃ j, c j = x) (p : ZMod n) (o : Bool) :
    view .none c p o = fun z => if P (p + sign o * z) then 1 else 0 := by
  funext z
  simp only [view, cap]
  by_cases h : P (p + sign o * z)
  · obtain ⟨j, hj⟩ := (hP _).1 h
    have hpos : 0 < count c (p + sign o * z) := Finset.card_pos.mpr ⟨j, by simp [hj]⟩
    simp only [h, ↓reduceIte]
    exact Nat.min_eq_right hpos
  · have h0 : count c (p + sign o * z) = 0 := by
      simp only [count, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ,
        true_implies]
      intro j hj
      exact h ((hP _).2 ⟨j, hj⟩)
    simp only [h, h0, ↓reduceIte]
    rfl

/-- The destination of a robot whose view (an indicator of `P`) is `V`. -/
theorem tower5_dest_of (alg : RingProgram) {n : ℕ} (c : Fin alg.robots → ZMod n)
    (P : ZMod n → Prop) [DecidablePred P] (hP : ∀ x, P x ↔ ∃ j, c j = x) (j : Fin alg.robots)
    (p : ZMod n) (hp : c j = p) (o : Bool) (V : ZMod n → ℕ)
    (hV : ∀ z, (if P (p + sign o * z) then 1 else 0) = V z) (mv : Move)
    (hmv : alg.move n V = mv) :
    dest .none alg c o j = p + sign o * mv.delta := by
  simp only [dest]
  rw [tower5_view_indicator c P hP, hp,
    show (fun z => if P (p + sign o * z) then 1 else 0) = V from funext hV, hmv]

/-- A robot whose view is a `stay` view stays. -/
theorem tower5_stay_of (alg : RingProgram) {n : ℕ} (c : Fin alg.robots → ZMod n)
    (P : ZMod n → Prop) [DecidablePred P] (hP : ∀ x, P x ↔ ∃ j, c j = x) (j : Fin alg.robots)
    (p : ZMod n) (hp : c j = p) (o : Bool) (V : ZMod n → ℕ)
    (hV : ∀ z, (if P (p + sign o * z) then 1 else 0) = V z) (hst : alg.move n V = .stay) :
    dest .none alg c o j = c j := by
  rw [tower5_dest_of alg c P hP j p hp o V hV _ hst, hp]
  simp [Move.delta]

/-- On the ring of five nodes (`m = 5`), the indicator of the nodes `0`, `1` and `3` seen from `0` with orientation `true` is the indicator of the offsets `0`, `1` and `3`: for every `z : ZMod m`, the left side tests whether `0 + sign true * z` is `0`, `1` or `3`, and the right side tests whether `z` itself is `0`, `1` or `3`. -/
theorem tower5_f_v1 : ∀ m, m = 5 → ∀ z : ZMod m,
    (if ((0 : ZMod m) + sign true * z = 0 ∨ (0 : ZMod m) + sign true * z = 1 ∨
      (0 : ZMod m) + sign true * z = 3) then 1 else 0 : ℕ) =
      if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0 := by
  rintro m rfl
  decide

/-- On the ring of five nodes (`m = 5`), none of `a + 1`, `a + 2`, `a + 3` equals `a`, and neither `a + 1` nor `a + 2` equals `a + 3`: for every `a : ZMod m`, `a + 1 ≠ a`, `a + 2 ≠ a`, `a + 3 ≠ a`, `a + 1 ≠ a + 3` and `a + 2 ≠ a + 3`. -/
theorem tower5_f_ne : ∀ m, m = 5 → ∀ a : ZMod m,
    a + 1 ≠ a ∧ a + 2 ≠ a ∧ a + 3 ≠ a ∧ a + 1 ≠ a + 3 ∧ a + 2 ≠ a + 3 := by
  rintro m rfl
  decide

/-- On the ring of five nodes (`m = 5`), the two destinations used from `a` and from `a + 3` with orientation `true` are as stated: for every `a : ZMod m`, a forward move (`Move.delta Move.fwd`) from `a` lands at `a + 1`, and a backward move (`Move.delta Move.bwd`) from `a + 3` lands at `a + 2`. -/
theorem tower5_f_dest : ∀ m, m = 5 → ∀ a : ZMod m,
    a + sign true * (Move.delta Move.fwd : ZMod m) = a + 1 ∧
    a + 3 + sign true * (Move.delta Move.bwd : ZMod m) = a + 2 := by
  rintro m rfl
  decide

/-- On the ring of five nodes (`m = 5`), the indicator of the three nodes `a`, `a + 1` and `a + 2` seen from `a` with orientation `true` is the indicator of the offsets `0`, `1` and `2`: for every `a z : ZMod m`, the left side tests whether `a + sign true * z` is `a`, `a + 1` or `a + 2`, and the right side tests whether `z` itself is `0`, `1` or `2`. -/
theorem tower5_f_Tat : ∀ m, m = 5 → ∀ a z : ZMod m,
    (if (a + sign true * z = a ∨ a + sign true * z = a + 1 ∨ a + sign true * z = a + 2)
      then 1 else 0 : ℕ) = if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0 := by
  rintro m rfl
  decide

/-- Every proposition `P` has a Boolean flag for it: there is a `b : Bool` with `b = true ↔ P`, taking the value `true` when `P` holds and `false` otherwise. -/
theorem tower5_exists_flag (P : Prop) : ∃ b : Bool, b = true ↔ P := by
  classical
  by_cases h : P
  · exact ⟨true, by simp [h]⟩
  · exact ⟨false, by simp [h]⟩

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
