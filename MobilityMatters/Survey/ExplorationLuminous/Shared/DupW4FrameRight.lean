module

public import MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2.A1Wide.Defs

@[expose] public section

/-!
Shared helpers for `A1Thin/Width4.lean` (`w4_frame_right`, `w4_visible`) and
`A1Uniform/Narrow.lean` (`A1U.rk_frame_right`, `A1U.rk_visible`), whose proofs were
identical up to the name. Both files keep their old names as thin applications of
the lemmas here; the statements are unchanged.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2

open MobilityMatters.Assemble.GridEgo in
/-- An oriented frame commutes with the quarter turn `qRotInv` to the right. -/
theorem dupW4_frame_right (f : GFrame) (hf : f.Oriented) (d : ℤ × ℤ) :
    qRotInv (f.fwd d) = f.fwd (qRotInv d) := by
  have hm : f.mirror = false := hf
  simp only [GFrame.fwd, hm, Bool.false_eq_true, ite_false]
  generalize f.turns.val = k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      GFrame.qRotInv_qRot, ← ih, GFrame.qRot_qRotInv]

open MobilityMatters.Assemble.GridEgo in
/-- The visible offsets of the view of radius two. -/
theorem dupW4_visible {a b : ℕ} (adv : Fin 4 → GFrame)
    (c : Fin 4 → (Fin a × Fin b) × Fin 1) (i : Fin 4) (d : ℤ × ℤ) (hd : mNorm d ≤ 2) :
    (adv i).fwd d ∈ (egoView a b 2 adv c i).visible ↔ A1W.inG a b (gAx (c i).1 + d) := by
  change (∃ q, mNorm (gAx q - gAx (c i).1) ≤ 2 ∧
    (adv i).fwd (gAx q - gAx (c i).1) = (adv i).fwd d) ↔ _
  simp only [(adv i).fwd_injective.eq_iff]
  constructor
  · rintro ⟨q, -, hq⟩
    have he : gAx (c i).1 + d = gAx q := by rw [← hq]; abel
    rw [he]
    have hx := q.1.isLt
    have hy := q.2.isLt
    simp only [A1W.inG, gAx]
    omega
  · intro h
    obtain ⟨q, hq⟩ := A1W.exists_node _ h
    have he : gAx q - gAx (c i).1 = d := by rw [hq]; abel
    exact ⟨q, he ▸ hd, he⟩

end MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2
