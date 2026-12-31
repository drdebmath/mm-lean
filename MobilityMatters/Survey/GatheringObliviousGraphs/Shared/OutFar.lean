module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.HypercubeRr
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.BoutFrameInjective
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06

@[expose] public section

/-!
# Shared: far words of the hypercube and the view marks of a three-node path

Source: [Cicerone2025Gathering] Corollary 1 p.8, §5.2 p.9 (helpers of the three-node-path proofs).

| Source | Lean name | Status |
| --- | --- | --- |
| helper (no survey claim): two words differing in two distinct coordinates | `outFar` | DEFINED |
| helper: a flip is not far from the word | `outFar_flip` | PROVED |
| helper: not far means equal or one flip | `out_eq_or_flip` | PROVED |
| helper: occupied frame words of a path or pair shape | `out_view_marks` | PROVED |

These replace the copies `dOutFar`, `dOutFarFlip`, `dOutEqOrFlip`, `dOutViewMarks` of
`HypercubeUPath3EndOutHighCOntoDOut` and `vOutFar`, `vOut_not_far_flip`, `vOut_eq_or_flip`,
`vOut_view_marks` of `HypercubeUPath3EndOutHighCOntoDOutVOut`.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared.OutFar

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06

/-- The words `p` and `q` are far: they differ in two distinct coordinates. -/
def outFar {d : ℕ} (p q : Fin d → Bool) : Prop :=
  ∃ i j, i ≠ j ∧ p i ≠ q i ∧ p j ≠ q j

/-- A word is not far from its neighbour `flipR p i`. -/
theorem outFar_flip {d : ℕ} (p : Fin d → Bool) (i : Fin d) :
    ¬ outFar (flipR p i) p := by
  rintro ⟨j, l, hjl, hj, hl⟩
  have ej : j = i := by
    by_contra h
    exact hj (flipR_of_ne p h)
  have el : l = i := by
    by_contra h
    exact hl (flipR_of_ne p h)
  exact hjl (ej.trans el.symm)

/-- Two words that are not far are equal or adjacent. -/
theorem out_eq_or_flip {d : ℕ} {p q : Fin d → Bool} (h : ¬ outFar p q) :
    p = q ∨ ∃ i, p = flipR q i := by
  classical
  by_cases he : ∃ i, p i ≠ q i
  · obtain ⟨i, hi⟩ := he
    right
    refine ⟨i, ?_⟩
    funext j
    by_cases hj : j = i
    · subst j
      rw [flipR_self]
      cases hp : p i <;> cases hq : q i <;> simp_all
    · rw [flipR_of_ne q hj]
      by_contra hn
      exact h ⟨i, j, fun hij => hj hij.symm, hi, hn⟩
  · left
    funext j
    by_contra hn
    exact he ⟨j, hn⟩

/-- The frame `hframe p π` turns a flip of the frame coordinate `i` into a flip of the node
coordinate `π i`. -/
theorem frame_flip {d : ℕ} (p z : Fin d → Bool)
    (π : Equiv.Perm (Fin d)) (i : Fin d) :
    hframe p π (flipR z i) = flipR (hframe p π z) (π i) := by
  funext l
  by_cases hl : l = π i
  · subst l
    rw [flipR_self]
    change xor (p (π i)) (flipR z i (π.symm (π i))) =
      !(xor (p (π i)) (z (π.symm (π i))))
    rw [π.symm_apply_apply, flipR_self]
    cases p (π i) <;> cases z i <;> rfl
  · have hs : π.symm l ≠ i := by
      intro h
      exact hl ((π.apply_symm_apply l).symm.trans (congrArg π h))
    rw [flipR_of_ne _ hl]
    change xor (p l) (flipR z i (π.symm l)) = xor (p l) (z (π.symm l))
    rw [flipR_of_ne _ hs]

private theorem frame_unit {d : ℕ} (p : Fin d → Bool)
    (π : Equiv.Perm (Fin d)) (i : Fin d) :
    hframe p π (unitW i) = flipR p (π i) := by
  have h : flipR (fun _ : Fin d => false) i = unitW i := by
    funext l
    by_cases hl : l = i <;> simp [flipR, unitW, hl]
  rw [← h, frame_flip, hframe_zero]

private theorem frame_eq {d : ℕ} {p q z w : Fin d → Bool} {π : Equiv.Perm (Fin d)}
    (h : hframe p π w = q) : hframe p π z = q ↔ z = w := by
  rw [← h]
  exact (MobilityMatters.Survey.GatheringObliviousGraphs.Shared.BoutFrameInjective.hframe_injective
    p π).eq_iff

/-- The occupied words `p`, (if `mid`) `flipR p (π a)`, `flipR (flipR p (π a)) (π b)` read in the
frame `π` of the robot at `p` are `0`, (if `mid`) `e_a`, `e_a + e_b`. -/
theorem out_view_marks {d k : ℕ} {c : Fin k → (Fin d → Bool)}
    {p : Fin d → Bool} {π : Equiv.Perm (Fin d)} {a b : Fin d} (mid : Prop)
    (hr : ∀ w, (∃ r, c r = w) ↔
      w = p ∨ (mid ∧ w = flipR p (π a)) ∨ w = flipR (flipR p (π a)) (π b))
    (z : Fin d → Bool) :
    (∃ r, c r = hframe p π z) ↔
      z = (fun _ => false) ∨ (mid ∧ z = unitW a) ∨ z = flipR (unitW a) b := by
  have ht : hframe p π (flipR (unitW a) b) = flipR (flipR p (π a)) (π b) := by
    rw [frame_flip, frame_unit]
  rw [hr]
  exact or_congr (frame_eq (hframe_zero p π))
    (or_congr (and_congr Iff.rfl (frame_eq (frame_unit p π a))) (frame_eq ht))

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared.OutFar
