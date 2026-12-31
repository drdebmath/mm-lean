module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.Shared.Helpers10

@[expose] public section

/-!
# Shared finite facts of the 5-ring tower start, EndAway: InAdjIn

Shared by `FiveTowerMoveAEndAwayInAdjIn` and `FiveTowerAwayStayEndAwayInAdjIn`, which both proved
these facts (hub task 6769). Source: [Navarra2025Oblivious] Theorem III.3, p.5 (supporting lemmas).

| source | Lean | status |
|---|---|---|
| [Navarra2025Oblivious] Thm III.3, p.5 | `iasc_f_three`, `iasc_f_two`, `iasc_adj` | PROVED (helpers) |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- Finite view facts for a robot starting on `3` when `m = 5`. -/
theorem iasc_f_three : ∀ m, m = 5 →
    (∀ z : ZMod m, (if ((3 : ZMod m) + sign true * z = 0 ∨ (3 : ZMod m) + sign true * z = 3 ∨
      (3 : ZMod m) + sign true * z = 4) then 1 else 0 : ℕ) =
      if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) ∧
    (∀ z : ZMod m, (if ((3 : ZMod m) + sign false * z = 0 ∨ (3 : ZMod m) + sign false * z = 3 ∨
      (3 : ZMod m) + sign false * z = 4) then 1 else 0 : ℕ) =
      if z = 0 ∨ z = 3 ∨ z = 4 then 1 else 0) ∧
    (3 : ZMod m) + sign true * (Move.delta Move.fwd : ZMod m) = 4 ∧
    (3 : ZMod m) + sign false * (Move.delta Move.bwd : ZMod m) = 4 := by
  rintro m rfl
  decide

/-- Finite view and move facts for the two-node phase on `{0, 4}` when `m = 5`. -/
theorem iasc_f_two : ∀ m, m = 5 →
    (∀ z : ZMod m, (if ((0 : ZMod m) + sign true * z = 0 ∨ (0 : ZMod m) + sign true * z = 4)
      then 1 else 0 : ℕ) = if z = 0 ∨ z = 4 then 1 else 0) ∧
    (∀ z : ZMod m, (if ((0 : ZMod m) + sign false * z = 0 ∨ (0 : ZMod m) + sign false * z = 4)
      then 1 else 0 : ℕ) = if z = 0 ∨ z = 1 then 1 else 0) ∧
    (∀ z : ZMod m, (if ((4 : ZMod m) + sign true * z = 0 ∨ (4 : ZMod m) + sign true * z = 4)
      then 1 else 0 : ℕ) = if z = 0 ∨ z = 1 then 1 else 0) ∧
    (∀ z : ZMod m, (if ((4 : ZMod m) + sign false * z = 0 ∨ (4 : ZMod m) + sign false * z = 4)
      then 1 else 0 : ℕ) = if z = 0 ∨ z = 4 then 1 else 0) ∧
    (0 : ZMod m) + sign true * (Move.delta Move.bwd : ZMod m) = 4 ∧
    (0 : ZMod m) + sign false * (Move.delta Move.fwd : ZMod m) = 4 ∧
    (4 : ZMod m) + sign true * (Move.delta Move.fwd : ZMod m) = 0 ∧
    (4 : ZMod m) + sign false * (Move.delta Move.bwd : ZMod m) = 0 := by
  rintro m rfl
  decide

/-- On two adjacent occupied nodes `4, 0`, every robot has a frame that sends it to the other
node (`hadjIn`). -/
theorem iasc_adj (alg : RingProgram) {n : ℕ} (h5 : n = 5)
    (hadjIn : alg.move n (fun z => if z = 0 ∨ z = 1 then 1 else 0) = .fwd ∨
      alg.move n (fun z => if z = 0 ∨ z = 4 then 1 else 0) = .bwd)
    (c : Fin alg.robots → ZMod n) (hP : ∀ x, (x = 0 ∨ x = 4) ↔ ∃ i, c i = x)
    (j : Fin alg.robots) :
    (c j = 0 → ∃ o, dest .none alg c o j = 4) ∧ (c j = 4 → ∃ o, dest .none alg c o j = 0) := by
  obtain ⟨v0t, v0f, v4t, v4f, d0t, d0f, d4t, d4f⟩ := iasc_f_two n h5
  refine ⟨fun hj => ?_, fun hj => ?_⟩
  · rcases hadjIn with hmv | hmv
    · exact ⟨false, (tower5_dest_of alg c _ hP j 0 hj false _ v0f _ hmv).trans d0f⟩
    · exact ⟨true, (tower5_dest_of alg c _ hP j 0 hj true _ v0t _ hmv).trans d0t⟩
  · rcases hadjIn with hmv | hmv
    · exact ⟨true, (tower5_dest_of alg c _ hP j 4 hj true _ v4t _ hmv).trans d4t⟩
    · exact ⟨false, (tower5_dest_of alg c _ hP j 4 hj false _ v4f _ hmv).trans d4f⟩

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
