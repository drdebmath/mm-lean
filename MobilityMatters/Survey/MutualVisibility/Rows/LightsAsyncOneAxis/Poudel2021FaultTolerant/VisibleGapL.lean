module

public import MobilityMatters.Survey.MutualVisibility.Shared.OlGaplLeOfSeen
public import MobilityMatters.Survey.MutualVisibility.Shared.OlGaplCommon
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.SafetySight

@[expose] public section

/-!
# Mutual visibility, Lights ASYNC one axis ([Poudel2021FaultTolerant] §5): the line gap

Stub of hub task #1768 (split), proved in hub task #1770.  Status: PROVED.

| source | Lean name | status |
| --- | --- | --- |
| [Poudel2021FaultTolerant] §5 sight fact (pp. 127-133, f = 0): the nearest robot of the line on a side is seen, so the seen line is nonempty and its gap is at most the distance to any robot of the line | `vpa_gapL` | PROVED |
| helper: a seen robot of the line bounds `gapL` | `gapL_le_of_seen` | PROVED |

The nearest robot of the horizontal line of `p` on the side of a robot `j` of that line is in sight
(opaque robots), so the line seen from `p` is nonempty and the line gap `gapL` is at most the
horizontal distance to `j`.  Pure plane geometry.
-/

namespace MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.VisibleGapL

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.Program
open MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.SafetySight

/-- A robot of the line of robot `i` in its sight is in the seen line, and bounds the line gap. -/
theorem gapL_le_of_seen {k : ℕ} (cf : Fin k → P × Fin 3) (i m : Fin k) (hmi : m ≠ i)
    (hsee : SeesOpaque (fun l => (cf l).1) i m) (h1 : (cf m).1 1 = (cf i).1 1)
    (h0 : (cf m).1 0 ≠ (cf i).1 0) :
    (lineL (cf i).1 (gview cf i)).Nonempty ∧
      gapL (cf i).1 (gview cf i) ≤ |(cf m).1 0 - (cf i).1 0| := by
  exact MobilityMatters.Survey.MutualVisibility.Shared.OlGaplLeOfSeen.ol_gapL_le_of_seen
    cf i m hmi hsee h1 h0

/-- The seen line is nonempty and its gap is at most the distance to any robot of the line. -/
theorem vpa_gapL {k : ℕ} (cf : Fin k → P × Fin 3) (i j : Fin k) (p : P) (hi : (cf i).1 = p)
    (hj1 : (cf j).1 1 = p 1) (hj0 : (cf j).1 0 ≠ p 0) :
    (lineL p (gview cf i)).Nonempty ∧ gapL p (gview cf i) ≤ |(cf j).1 0 - p 0| := by
  exact MobilityMatters.Survey.MutualVisibility.Shared.OlGaplCommon.ol_gapL_common cf i j p hi hj1 hj0

end MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.VisibleGapL
