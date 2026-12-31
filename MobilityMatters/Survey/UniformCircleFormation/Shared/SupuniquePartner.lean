module

public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers01

@[expose] public section

/-!
# Uniform circle formation: a member of a two-point set has a partner

Shared proof of the lemma that was copied as `supUnique_partner`, `dbd_two`, `p4e_partner`,
`p3e_partner` (cleanup #5048). Source: [Flocchini2017Uniform] §5.2 (every marked edge of a
supporting polygon holds exactly two points, so each of them has a companion).

| Source | Lean name | Status |
| --- | --- | --- |
| §5.2 (companion of a point on a marked edge) | `ucf_two_partner` | PROVED |

Proof: `s.erase x` has one element. Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane

/-- In a finite set of two points, every member `x` has another member `y ≠ x`. -/
theorem ucf_two_partner {s : Finset P} (hs : s.card = 2) {x : P} (hx : x ∈ s) :
    ∃ y ∈ s, y ≠ x := by
  classical
  have h1 : (s.erase x).card = 1 := by rw [Finset.card_erase_of_mem hx, hs]
  obtain ⟨y, hy⟩ := Finset.card_pos.1 (by omega : 0 < (s.erase x).card)
  exact ⟨y, Finset.mem_of_mem_erase hy, Finset.ne_of_mem_erase hy⟩

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
