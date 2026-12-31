module

public import MobilityMatters.Survey.EvacuationDiskThreeSector.Plan

@[expose] public section

/-! The same A4 sector protocol with an arbitrary positive team size.
Definitions allow any natural k; feasibility is asserted only for k > 0. -/
namespace MobilityMatters.Survey.EvacuationDisk.Sector
abbrev Point := EuclideanSpace ℝ (Fin 2)
noncomputable def sector (k : ℕ) : ℝ := 2 * Real.pi / (k : ℝ)
noncomputable def scanEnd (k : ℕ) : ℝ := 1 + sector k
noncomputable def meetingTime (k : ℕ) : ℝ := 2 + sector k
noncomputable def bound (k : ℕ) : ℝ := 3 + sector k
noncomputable def angle {k : ℕ} (i : Fin k) : ℝ := (i.val : ℝ) * sector k
noncomputable def start {k : ℕ} (i : Fin k) : Point := circlePoint (angle i)
noncomputable def finish {k : ℕ} (i : Fin k) : Point := circlePoint (angle i + sector k)
noncomputable def baseline {k : ℕ} (i : Fin k) (t : ℝ) : Point :=
  if t ≤ 1 then t • start i
  else if t ≤ scanEnd k then circlePoint (angle i + (t - 1))
  else if t ≤ meetingTime k then (meetingTime k - t) • finish i
  else 0
noncomputable def path {k : ℕ} (w : OneExit) (i : Fin k) (t : ℝ) : Point :=
  if t ≤ meetingTime k then baseline i t
  else min (t - meetingTime k) 1 • w.exit.pos

/-- This is literally the existing three-robot protocol, not a new algorithm. -/
theorem path_three_eq : @path 3 = ThreeSector.path := rfl
end MobilityMatters.Survey.EvacuationDisk.Sector
