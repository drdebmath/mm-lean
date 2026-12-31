module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common

@[expose] public section

/-!
# Shared cut and orbit helpers for the 5-ring tower adversaries

Shared by `RingRRUC/FiveTowerMoveTTowardManyAdjOutEndInMidMove.lean` (`emMoveCut`,
`emMoveOrbit`) and `RingRRUC/FiveTowerMoveTTowardManyAdjOutMidMove.lean` (`midMoveCut`,
`midMoveOrbit`): the statements and proofs were identical.  Both helpers are
self-contained, using only `Fin`, `Monotone` and `Function.Surjective` / the
step hypothesis, so no file-local definition moves with them.  No survey claim.

| Source | Lean name | Status |
| --- | --- | --- |
| helper, no survey claim | `cut_first_nonzero` | PROVED |
| helper, no survey claim | `orbit_of_step` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared

/-- In a monotone, surjective labelling `l : Fin k → Fin 3`, the first robot
whose label is nonzero has label `1`, and a robot lies strictly before it
exactly when its label is `0`. -/
theorem cut_first_nonzero {k : ℕ} {l : Fin k → Fin 3}
    (hl : Monotone l) (hs : Function.Surjective l) :
    ∃ a : Fin k, l a = 1 ∧ ∀ i : Fin k, i.val < a.val ↔ l i = 0 := by
  classical
  obtain ⟨b, hb⟩ := hs 1
  have hne : ∃ n : ℕ, ∃ i : Fin k, i.val = n ∧ l i ≠ 0 :=
    ⟨b.val, b, rfl, by rw [hb]; decide⟩
  obtain ⟨a, ha, hla⟩ := Nat.find_spec hne
  have hmin (i : Fin k) (hi : l i ≠ 0) : a.val ≤ i.val := by
    rw [ha]
    exact Nat.find_min' hne ⟨i, rfl, hi⟩
  have hab : a ≤ b := hmin b (by rw [hb]; decide)
  have hle : l a ≤ 1 := hb ▸ hl hab
  have hsmall : ∀ u : Fin 3, u ≤ 1 → u ≠ 0 → u = 1 := by decide
  refine ⟨a, hsmall (l a) hle hla, fun i => ⟨?_, ?_⟩⟩
  · intro hi
    by_contra hn
    exact (not_le_of_gt hi) (hmin i hn)
  · intro hi
    apply lt_of_not_ge
    intro h
    exact hla (le_antisymm (hi ▸ hl h) (Fin.zero_le _))

/-- A stepwise extension property yields a sequence starting at `x`, staying
in the invariant `I` at each time, with consecutive terms related by `R`. -/
theorem orbit_of_step {α : Type*} (I : ℕ → α → Prop) (R : ℕ → α → α → Prop)
    (x : α) (hx : I 0 x) (h : ∀ t y, I t y → ∃ z, I (t + 1) z ∧ R t y z) :
    ∃ f : ℕ → α, f 0 = x ∧ (∀ t, I t (f t)) ∧ ∀ t, R t (f t) (f (t + 1)) := by
  classical
  let f : (t : ℕ) → {y : α // I t y} := fun t =>
    Nat.rec (motive := fun t => {y : α // I t y}) ⟨x, hx⟩
      (fun t y => ⟨Classical.choose (h t y.val y.property),
        (Classical.choose_spec (h t y.val y.property)).1⟩) t
  exact ⟨fun t => (f t).val, rfl, fun t => (f t).property, fun t =>
    (Classical.choose_spec (h t (f t).val (f t).property)).2⟩

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared
