module

public import MobilityMatters.Survey.PartitioningPlane.Models.KEpf

@[expose] public section

/-!
# Three helpers of the rows of `k_epf` (hub task #7084)

Moved unchanged from `Rows/KEpf.lean` and `Rows/KEpf/Part2.lean`, which each had a copy.

| content | Lean name | status |
|---|---|---|
| with unlimited visibility a robot sees all the occupied points | `mem_visiblePositions` | PROVED |
| the view of a robot in a frame | `viewAt` | DEFINED |
| on a team the family allows, the team-free program runs as itself | `uniformRun_of_ok` | PROVED |
-/

namespace MobilityMatters.Survey.PartitioningPlane.RowsKEpf

open MobilityMatters.Common
open MobilityMatters.Plane
open MobilityMatters.Formalization
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Compose

noncomputable section

/-- What a robot sees with unlimited visibility: all the occupied points. -/
theorem mem_visiblePositions {k : ℕ} (fr : Frame) (p : Config k) (i : Fin k) (x : P) :
    x ∈ visiblePositions .unlimited fr p i ↔ ∃ j, fr.toLocal (p j) = x := by
  simp only [visiblePositions, Multiset.mem_cons, Multiset.mem_map, Finset.mem_val]
  constructor
  · rintro (h | ⟨j, -, h⟩)
    · exact ⟨i, h.symm⟩
    · exact ⟨j, h⟩
  · rintro ⟨j, h⟩
    by_cases hj : j = i
    · subst hj; exact Or.inl h.symm
    · exact Or.inr ⟨j, by simp [visibleRobots, hj, Visibility.Sees, SeesUnlimited], h⟩

/-- The view of robot `i` in the frame `fr`. -/
def viewAt {k : ℕ} (fr : Frame) (p : Config k) (i : Fin k) : View .none :=
  ⟨fr.toLocal (p i), Multiplicity.observe .none (visiblePositions .unlimited fr p i)⟩

/-- On a team the family allows, the team-free program runs as itself. -/
theorem uniformRun_of_ok {axes : PlaneAxes} {goal : PlaneGoal} {R : Readings axes}
    (hidle : R.AdmitsIdle goal) (u : UniformAlgo R goal) {k : ℕ} (hk : TeamOk goal.team k) :
    uniformRun axes goal R hidle u () k = ⟨k, u.1.run k, u.2 k hk⟩ := by
  unfold uniformRun
  exact dite_eq_left hk

end

end MobilityMatters.Survey.PartitioningPlane.RowsKEpf
