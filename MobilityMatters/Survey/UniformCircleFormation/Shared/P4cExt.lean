module

public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers01

@[expose] public section

/-!
# Shared point extensionality for the plane (cleanup #4991)

| Source | Lean name | Status |
| --- | --- | --- |
| extensionality of plane points by coordinates `0` and `1` (cleanup of `p4c_ext`, `p3g_ext`, `p3t_ext`) | `p4c_ext` | PROVED |

Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
open MobilityMatters.Plane

/-- Extensionality for points of the plane: two points with equal coordinates `0` and `1` are equal. -/
theorem p4c_ext {u v : P} (h0 : u.ofLp 0 = v.ofLp 0) (h1 : u.ofLp 1 = v.ofLp 1) : u = v := by
  apply WithLp.ofLp_injective
  funext i
  fin_cases i
  · simpa using h0
  · simpa using h1

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
