module

public import MobilityMatters.Formalization.Bound.Gathering.DefectedFsyncNonRigid
public import MobilityMatters.Survey.Gathering.DefectedFsyncNonRigid.Main
public import MobilityMatters.Survey.Gathering.DefectedFsyncNonRigid.CertSmall
public import MobilityMatters.Survey.Gathering.DefectedFsyncNonRigid.CertA
public import MobilityMatters.Survey.Gathering.DefectedFsyncNonRigid.CertB3
public import MobilityMatters.Survey.Gathering.DefectedFsyncNonRigid.CertK
public import MobilityMatters.Survey.Gathering.DefectedFsyncNonRigid.RelB1n1
public import MobilityMatters.Survey.Gathering.DefectedFsyncNonRigid.RelB1n2
public import MobilityMatters.Survey.Gathering.DefectedFsyncNonRigid.RelB1n3
public import MobilityMatters.Survey.Gathering.DefectedFsyncNonRigid.RelB1n6
public import MobilityMatters.Survey.Gathering.DefectedFsyncNonRigid.CertB1n3
public import MobilityMatters.Survey.Gathering.DefectedFsyncNonRigid.RelB2n1
public import MobilityMatters.Survey.Gathering.DefectedFsyncNonRigid.CertB2n3
public import MobilityMatters.Survey.Gathering.DefectedFsyncNonRigid.CertB2n4
public import MobilityMatters.Survey.Gathering.DefectedFsyncNonRigid.CertB2n5
public import MobilityMatters.Survey.Gathering.DefectedFsyncNonRigid.CertB2n6

@[expose] public section

/-!
# gathering / defected_fsync_non_rigid: optimal colours (hub task 6082)

| source | Lean name | status |
|---|---|---|
| colour optimality with the class of [Shukla2026Gathering] Thm 4.1 (`n = 4`, `K = 2`, FSYNC, non-rigid), `Claims.gathering.obligation_optimal_colours_defected_fsync_non_rigid_at_model` | `optimal_colours_defected_fsync_non_rigid` | PROVED |

The row says that `0` colours suffice for four robots, so the content is a program that gathers every
`(4, 2)`-defected run with non-rigid moves.

**Declared deviations.**

1. The program is not Algorithm 1 of [Shukla2026Gathering]. The row asks for *some* program, and
   Algorithm 1 as printed appears not to gather four robots on the `60°` rhombus (a remark; it is not
   proved here). The program here
   (`DefectedFsyncNonRigid.goal`), on the triangle of the robot and the two points it sees: the
   midpoint of the unique longest side; for exactly two longest sides the point with the weights `0.9`
   (apex), `0.05`, `0.05`; the centroid of an equilateral triangle; and, for a robot at a base vertex
   of a `30°-30°-120°` triangle, the point with the weights `0.7` (own point), `0.15`, `0.15`. A robot
   that sees one point goes to the midpoint.
2. One part of the proof is a stored case tree: about `52000` leaves in `14` certificate files
   (`CertSmall`, `CertA`, `CertB3`, `CertK`, `RelB1n1`, `RelB1n2`, `RelB1n3`, `RelB1n6`,
   `CertB1n3`, `RelB2n1`, `CertB2n3`, `CertB2n4`, `CertB2n5`, `CertB2n6`). The checker is a Lean
   function that is proved sound; it is evaluated by the kernel
   (`decide +kernel`), so only the standard axioms are used. The certificates are plain numerals with
   the choices of the tree and the indices of contradictory constraints; the multipliers are recomputed
   exactly in the kernel. The generator (`gen.cpp`, `mkcert.py`) is posted on hub task 6082.

**The proof.**

* `Geometry`: from some round on every move is rigid; at most three points gather; so it is enough that
  no rigid run keeps four distinct points for ever (`row_of_injective`).
* `Check`, `Sound`, `Config`, `Tree`, `Round`, `Step`: the checker and its soundness (`tree_sound`):
  an accepted certificate excludes every infinite run from the configurations of its root.
* `Kite`: two robots at the apexes of two isosceles triangles over the same base; the ratio of height
  and base shrinks by a constant factor in every round, so this ends (`escKite_at`).
* `Main`: a `30°-30°-120°` triangle in use is excluded by the roots `B1`, `B2`, `B3` (used by both base
  robots, by one, by the apex only; `thin_unused`), and without such triangles the root `A` (the side
  `01` is a longest one) excludes every infinite run (`no_live_nx`).
-/

namespace MobilityMatters.Survey.Gathering.RowsDefectedFsyncNonRigid

open MobilityMatters.Survey.Gathering.DefectedFsyncNonRigid

/-- All certificates are accepted. -/
theorem certs : Certs where
  k0 := ⟨_, certK0⟩
  k := ⟨_, certK⟩
  a := ⟨_, certA⟩
  rel1 k hk := by
    simp only [keysB1, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [⟨_, relB1_0⟩, ⟨_, relB1_1⟩, ⟨_, relB1_2⟩, ⟨_, relB1_3⟩, ⟨_, relB1_4⟩, ⟨_, relB1_5⟩,
      ⟨_, relB1_6⟩, ⟨_, relB1_7⟩]
  b1 ks hks := by
    replace hks : ks ∈ [[0], [1], [2], [0, 1], [0, 2], [1, 2], [0, 1, 2]] := hks
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hks
    rcases hks with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [⟨_, certB1_0⟩, ⟨_, certB1_1⟩, ⟨_, certB1_2⟩, ⟨_, certB1_3⟩, ⟨_, certB1_4⟩,
      ⟨_, certB1_5⟩, ⟨_, certB1_6⟩]
  rel2 k hk := by
    simp only [keysB2, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    exacts [⟨_, relB2_0⟩, ⟨_, relB2_1⟩]
  b2 ks hks := by
    replace hks : ks ∈ [[0], [1], [2], [0, 1], [0, 2], [1, 2], [0, 1, 2]] := hks
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hks
    rcases hks with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [⟨_, certB2_0⟩, ⟨_, certB2_1⟩, ⟨_, certB2_2⟩, ⟨_, certB2_3⟩, ⟨_, certB2_4⟩,
      ⟨_, certB2_5⟩, ⟨_, certB2_6⟩]
  b3 := ⟨_, certB3⟩

/-- The row follows once no rigid run keeps four distinct points for ever. The witness is
`DefectedPointsView.witness`. -/
theorem row_of_injective
    (hI : ∀ pos, RigidRun pos → ¬ ∀ t, Function.Injective (pos t)) :
    Claims.gathering.obligation_optimal_colours_defected_fsync_non_rigid
      Models.model_defected_fsync_non_rigid
      Models.model_defected_fsync_non_rigid_assumptions := by
  refine ⟨⟨alg, 0, ⟨DefectedPointsView.witness, ⟨by change 3 ≤ 4; omega, rfl⟩⟩,
    fun _ _ => le_rfl, trivial, trivial, ?_⟩, fun _ _ ⟨w, hw⟩ _ => ⟨w, hw, Nat.zero_le _⟩⟩
  rintro ⟨n, δ, hδ, start⟩ hw
  obtain rfl : n = 4 := hw.2
  exact gathers_of_rigid (gathers_of_injective hI) hδ start

/-- **`0` colours are optimal in the class of [Shukla2026Gathering] Thm 4.1.** -/
theorem optimal_colours_defected_fsync_non_rigid :
    Claims.gathering.obligation_optimal_colours_defected_fsync_non_rigid_at_model :=
  row_of_injective (no_injective_run certs)

end MobilityMatters.Survey.Gathering.RowsDefectedFsyncNonRigid
