module

public import MobilityMatters.Survey.Gathering.Rows.LightsAsync.NakaiN.EventCore
public import MobilityMatters.Survey.Gathering.Rows.LightsAsync.NakaiN.Exit

@[expose] public section

/-!
# Place the pending SIM stops on one line

| Source | Lean name | Status |
| --- | --- | --- |
| Nakai et al. (2021), Corollary 1, p. 22 | `election_exit_on_one_line` | PROVED |

The switch condition `ElectionExit` records a collinear snapshot of one simulated
ElectOneLDS round from a noncollinear configuration `p`; the every-team geometric
`exit_line` (piece Exit) then puts every position and queued stop on that line.
-/

namespace MobilityMatters.Survey.Gathering.NakaiN

open Classical MobilityMatters.Common MobilityMatters.Plane
open MobilityMatters.Assemble.Plane MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.Gathering.Models
open Nakai (cS cM cE)

theorem election_exit_on_one_line {n : ℕ} {s : NState n}
    (h : ElectionExit s) : OnOneLine s := by
  obtain ⟨p, hp, hs, hy⟩ := h.trace
  exact exit_line hp hs hy h.col

end MobilityMatters.Survey.Gathering.NakaiN
