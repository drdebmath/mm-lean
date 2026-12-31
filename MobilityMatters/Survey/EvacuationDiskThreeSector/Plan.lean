module

public import MobilityMatters.Survey.EvacuationDisk

@[expose] public section

/-! The deterministic three-sector spread--scan--rendezvous--exit protocol.
Kinematics, discovery, communication and the real bound are proved in the
sibling Geometry, Motion and Bridge modules. -/
namespace MobilityMatters.Survey.EvacuationDisk.ThreeSector

abbrev Point := EuclideanSpace ℝ (Fin 2)
noncomputable def sector : ℝ := 2 * Real.pi / 3
noncomputable def scanEnd : ℝ := 1 + sector
noncomputable def meetingTime : ℝ := 2 + sector
noncomputable def bound : ℝ := 3 + sector
noncomputable def angle (i : Fin 3) : ℝ := (i.val : ℝ) * sector
noncomputable def start (i : Fin 3) : Point := circlePoint (angle i)
noncomputable def finish (i : Fin 3) : Point := circlePoint (angle i + sector)

noncomputable def baseline (i : Fin 3) (t : ℝ) : Point :=
  if t ≤ 1 then t • start i
  else if t ≤ scanEnd then circlePoint (angle i + (t - 1))
  else if t ≤ meetingTime then (meetingTime - t) • finish i
  else 0

noncomputable def path (w : OneExit) (i : Fin 3) (t : ℝ) : Point :=
  if t ≤ meetingTime then baseline i t
  else min (t - meetingTime) 1 • w.exit.pos

end MobilityMatters.Survey.EvacuationDisk.ThreeSector
