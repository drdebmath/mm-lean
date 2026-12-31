module

public import MobilityMatters.Assemble.Plane.Symmetry

@[expose] public section

/-!
# The starts that Theorem 4 of [Bhagat2021kCircle] excludes

The two rows of the variant `k_epf` of the family `partitioning-plane` are stated on the
complement of the class defined here (`INSTANCE_CLASS` and `ROW_BINDINGS` of
`scripts/formalize.py`).  The file is below the claims, so that they can name the class.

| source | Lean name | status |
|---|---|---|
| [Bhagat2021kCircle] Theorem 1 with `I5`, p. 6: `C(0) ∈ I5` and an odd group size | `IsI5Odd` | DEFINED |

**Reading notes.**
* The paper's `k` is the group size, `n / |F|` here; its `m` is `|F|`.
* The y-axis of the paper passes through the centroid of `F`.  Here it is a vertical line
  `x = c`; the symmetry of `F` about it makes `c` the abscissa of the centroid.
* The symmetry of `F ∪ R` is that of `F` and of `R` separately, as the paper defines it (p. 5:
  "if both the sets F and R(t) are symmetric about the y-axis").
-/

namespace MobilityMatters.Survey.PartitioningPlane

open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Symmetry (northMirror)

/-- **The excluded class of Theorem 4** ([Bhagat2021kCircle] p. 23, with Theorem 1 and `I5`,
p. 6): a vertical line `x = c` is a line of symmetry of the robots and of the fixed points, no
robot is on it, some fixed point is on it, and the group size `n / |F|` is odd. -/
def IsI5Odd (w : PlaneWorld) : Prop :=
  ∃ c : ℝ, (∀ i, ∃ j, w.2.start j = northMirror c (w.2.start i)) ∧
    w.2.pattern.map (northMirror c) = w.2.pattern ∧
    (∀ i, w.2.start i 0 ≠ c) ∧ (∃ q ∈ w.2.pattern, q 0 = c) ∧
    Odd (w.1 / Multiset.card w.2.pattern)

end MobilityMatters.Survey.PartitioningPlane
