module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkSymmetryShift
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkAxisCut
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LteDotNe

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLockedGeom

@[expose] public section

/-!
# Target maps commute with the symmetries of the set

Flocchini2017Uniform (arXiv), §4.1, printed pp. 25–27. Subtask of #1039 (parent #1032).
Every target map of a Valid set on its SEC commutes, on the set, with every similarity
frame that maps the set onto itself.

Proof. Rotations (`0 < det`): `lss_rot_shift` gives the rank shift `k` and the turn `2kπ/n`;
the order isomorphism sends the `k`-th successor to the `k`-th successor in the regular
polygon, which lies at clockwise angle `2kπ/n`, as does the rotated target (`lte_rot`).
Reflections: in the first two guards an orientation-reversing symmetry fixing the centre is
the reflection in an axis (`lte_axis_of_refl`), a contradiction. In the third guard the
reflection in an occupied axis through a fixed point `x0` commutes with the target map
(`lte_fixed`, clockwise angles at `x0`). In the fourth guard the reflection in the guard's
axis commutes (`lte_cut`): both the target map and its conjugate satisfy the guard, and the
nearest minimal-distance target is unique (`lte_near_unique`); two order isomorphisms that
agree at one point agree everywhere (`lte_anchor`). Any other reflection is that
reflection composed with a rotation symmetry. `lac_cut` is not used: its no-fixed-point
hypothesis need not hold in the fourth guard.

| Source | Lean name | Status |
| --- | --- | --- |
| Remark 4.1.13 and Prop. 4.1.16, pp. 26–27 | `lte_equivariant` | PROVED (stated in `AsyncCircleLockedGeom`, re-exported here, hub task 6473) |

The lemmas named above (`lte_rot`, `lte_fixed`, `lte_cut`, `lte_anchor`, `lte_near_unique`) were
moved to `AsyncCircleLockedGeom` with the same statements and proofs.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
