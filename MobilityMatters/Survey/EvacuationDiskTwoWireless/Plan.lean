module

public import MobilityMatters.Survey.EvacuationDisk
public import MobilityMatters.Survey.EvacuationDiskThreeSector.Motion

@[expose] public section

/-! Opposite-boundary searches with unit-speed chord evacuation, Algorithm A2.
Geometry, sharp cost, physicality and the exact source export are proved in
sibling modules. The generic path-concatenation component is reused, not copied. -/
namespace MobilityMatters.Survey.EvacuationDisk.TwoWireless
noncomputable def angle (w : OneExit) : ℝ := Classical.choose (exists_angle w.exit)
noncomputable def theta (w : OneExit) : ℝ :=
  if angle w ≤ Real.pi then angle w else 2 * Real.pi - angle w
noncomputable def finder (w : OneExit) : Fin 2 :=
  if angle w ≤ Real.pi then 0 else 1
noncomputable def discoveryTime (w : OneExit) : ℝ := 1 + theta w
noncomputable def bound : ℝ := 1 + 2 * Real.pi / 3 + Real.sqrt 3

noncomputable def path (w : OneExit) (i : Fin 2) (t : ℝ) : Point :=
  if t ≤ discoveryTime w then baseline i t
  else travel (baseline i (discoveryTime w)) w.exit.pos (t - discoveryTime w)
end MobilityMatters.Survey.EvacuationDisk.TwoWireless
