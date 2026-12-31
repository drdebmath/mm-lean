module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.HypercubeRr

@[expose] public section

/-!
# Shared: frame words of the corners of a square of the hypercube

Common proof of the `hframe_sq` helper repeated in `HypercubeUPath3FarSquare.lean`
(`HypercubeUPath3Far.hframe_sq`) and `HypercubeUPath3Near.lean` (`HypercubeUPath3Near.hframe_sq`)
(hub task #5092).  Each file defines its own `sqN`, `frS` and `relS` with the same bodies; the lemma
here is stated for the written-out functions, so each file's `hframe_sq` is a one-line application
(by definitional unfolding).  No survey claim.

| Source | Lean name | Status |
| --- | --- | --- |
| helper of [Cicerone2025Gathering] Corollary 1 p.8 proofs | `hframe_sq_corner` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HframeSq

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- **The frame words of the corners** (`sqN`, `frS`, `relS` written out): through the frame
`1` or `swap a b` (by `f`) of a robot at the corner `v` of the square spanned at `y` by `a, b`, the
word `z` names the corner `w` iff `z` is `false` outside the coordinates `a, b` and `(z a, z b)` is
the (possibly swapped) coordinatewise difference of `v` and `w`. -/
theorem hframe_sq_corner {d : ℕ} (y : Fin d → Bool) {a b : Fin d} (hab : a ≠ b)
    (v w : Bool × Bool) (f : Bool) (z : Fin d → Bool) :
    hframe (fun l => xor (y l) (xor (v.1 && decide (l = a)) (v.2 && decide (l = b))))
        (if f then Equiv.swap a b else 1) z =
        (fun l => xor (y l) (xor (w.1 && decide (l = a)) (w.2 && decide (l = b)))) ↔
      (∀ l, l ≠ a → l ≠ b → z l = false) ∧
        (z a, z b) = (if f then (xor v.2 w.2, xor v.1 w.1) else (xor v.1 w.1, xor v.2 w.2)) := by
  have bx : ∀ p q r s : Bool, (xor (xor p q) r = xor p s) ↔ r = xor q s := by
    intro p q r s; cases p <;> cases q <;> cases r <;> cases s <;> decide
  have hsa : (if f then Equiv.swap a b else (1 : Equiv.Perm (Fin d))).symm a =
      if f then b else a := by
    cases f <;> first | rfl | simp
  have hsb : (if f then Equiv.swap a b else (1 : Equiv.Perm (Fin d))).symm b =
      if f then a else b := by
    cases f <;> first | rfl | simp
  have hso : ∀ l, l ≠ a → l ≠ b →
      (if f then Equiv.swap a b else (1 : Equiv.Perm (Fin d))).symm l = l := by
    intro l h1 h2; cases f <;> first | rfl | simp [Equiv.swap_apply_of_ne_of_ne h1 h2]
  have key : ∀ l, (hframe (fun l => xor (y l) (xor (v.1 && decide (l = a)) (v.2 && decide (l = b))))
        (if f then Equiv.swap a b else 1) z l =
        xor (y l) (xor (w.1 && decide (l = a)) (w.2 && decide (l = b)))) ↔
      z ((if f then Equiv.swap a b else (1 : Equiv.Perm (Fin d))).symm l) =
        xor (xor (v.1 && decide (l = a)) (v.2 && decide (l = b)))
        (xor (w.1 && decide (l = a)) (w.2 && decide (l = b))) :=
    fun l => bx (y l) _ _ _
  constructor
  · intro h
    refine ⟨fun l h1 h2 => ?_, ?_⟩
    · have e := (key l).mp (congrFun h l)
      rw [hso l h1 h2] at e
      rw [e]; simp [h1, h2]
    · have ea := (key a).mp (congrFun h a)
      have eb := (key b).mp (congrFun h b)
      rw [hsa] at ea
      rw [hsb] at eb
      cases f <;> simp [hab, Ne.symm hab] at ea eb <;> simp [ea, eb]
  · rintro ⟨h0, hab'⟩
    have ha : z a = (if f then (xor v.2 w.2, xor v.1 w.1) else (xor v.1 w.1, xor v.2 w.2)).1 :=
      congrArg Prod.fst hab'
    have hb : z b = (if f then (xor v.2 w.2, xor v.1 w.1) else (xor v.1 w.1, xor v.2 w.2)).2 :=
      congrArg Prod.snd hab'
    funext l
    rw [key]
    by_cases h1 : l = a
    · rw [h1, hsa]
      cases f <;> simp [hab] at ha hb ⊢ <;> simp [ha, hb]
    · by_cases h2 : l = b
      · rw [h2, hsb]
        cases f <;> simp [Ne.symm hab] at ha hb ⊢ <;> simp [ha, hb]
      · rw [hso l h1 h2, h0 l h1 h2]; simp [h1, h2]

end MobilityMatters.Survey.GatheringObliviousGraphs.HframeSq
