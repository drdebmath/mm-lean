module

public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.SafetySight

@[expose] public section

/-!
# Mutual visibility: a seen robot of the line bounds the line gap (shared helper)

| source | Lean name | status |
| --- | --- | --- |
| [Poudel2021FaultTolerant] §5 sight fact (f = 0): a robot of the line of `i` in its sight is in the seen line and bounds the line gap | `ol_gapL_le_of_seen` | PROVED |

Shared by `VisibleGapL.gapL_le_of_seen` and `OneLineStepNC.ol_gapL_le_of_seen`, which were
identical copies.
-/

namespace MobilityMatters.Survey.MutualVisibility.Shared.OlGaplLeOfSeen

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.Program
open MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.SafetySight

/-- A robot of the line of robot `i` in its sight is in the seen line, and bounds the line gap. -/
theorem ol_gapL_le_of_seen {k : ℕ} (cf : Fin k → P × Fin 3) (i m : Fin k) (hmi : m ≠ i)
    (hsee : SeesOpaque (fun l => (cf l).1) i m) (h1 : (cf m).1 1 = (cf i).1 1)
    (h0 : (cf m).1 0 ≠ (cf i).1 0) :
    (lineL (cf i).1 (gview cf i)).Nonempty ∧
      gapL (cf i).1 (gview cf i) ≤ |(cf m).1 0 - (cf i).1 0| := by
  have hmem : cf m ∈ lineL (cf i).1 (gview cf i) := by
    unfold lineL
    rw [Finset.mem_filter]
    refine ⟨(mem_gview cf i (cf m)).2 ⟨m, Or.inr ⟨hmi, hsee⟩, rfl⟩, h1, ?_⟩
    intro h
    exact h0 (by rw [h])
  refine ⟨⟨_, hmem⟩, ?_⟩
  unfold gapL
  split_ifs with hn
  · exact Finset.inf'_le (fun x : P × Fin 3 => |x.1 0 - (cf i).1 0|) hmem
  · exact absurd ⟨_, hmem⟩ hn

end MobilityMatters.Survey.MutualVisibility.Shared.OlGaplLeOfSeen
