module

public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers01

@[expose] public section

/-!
# Uniform circle formation: members of a two-point set

Source: elementary `Finset` fact (no paper statement). The lemma was proved identically as
`supUnique_two`, `p4e_two`, `p3e_two` (cleanup task #5142); those names are now thin applications
of `ucf_two`.

| Source | Lean name | Status |
| --- | --- | --- |
| helper (no paper statement) | `ucf_two` | PROVED |

Proof: unfold `Finset.card_eq_two` and case split. Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane

/-- In a finite set `s` of two points containing distinct `u` and `v`, every member `w` is `u` or `v`. -/
theorem ucf_two {s : Finset P} (hs : s.card = 2) {u v w : P} (hu : u ∈ s) (hv : v ∈ s)
    (huv : u ≠ v) (hw : w ∈ s) : w = u ∨ w = v := by
  classical
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv hw
  rcases hw with rfl | rfl <;> rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp_all

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
