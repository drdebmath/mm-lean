module

public import MobilityMatters.Survey.EvacuationDiskTwoWireless.Geometry
public import MobilityMatters.Survey.EvacuationDiskTwoWireless.Motion
public import MobilityMatters.Survey.EvacuationDiskTwoWireless.CostBound

@[expose] public section

/-! Algorithm A3: two opposite search fronts, and a short-arc robot returning
through the centre. Actual chord travel reuses the A2 component. -/
namespace MobilityMatters.Survey.EvacuationDisk.ThreeWireless
abbrev Point := EuclideanSpace ℝ (Fin 2)
noncomputable def y : ℝ := 4 * Real.pi / 9 + 2 * Real.sqrt 3 / 3 - 401 / 300
noncomputable def searchEnd : ℝ := Real.pi - y / 2
noncomputable def qAngle : ℝ := Real.pi + y / 2
noncomputable def alpha : ℝ := searchEnd - y - 1
noncomputable def bound : ℝ := 3 + y + 1 / 200
noncomputable def angle (w : OneExit) : ℝ := TwoWireless.angle w
noncomputable def offset (w : OneExit) : ℝ :=
  if angle w < y then angle w
  else if angle w ≤ qAngle then angle w - y
  else 2 * Real.pi - angle w
noncomputable def discoveryTime (w : OneExit) : ℝ := 1 + offset w
noncomputable def finder (w : OneExit) : Fin 3 :=
  if angle w < y then 2 else if angle w ≤ qAngle then 0 else 1
noncomputable def base0 (t : ℝ) : Point :=
  if t ≤ 1 then t • circlePoint y else circlePoint (y + (t - 1))
noncomputable def base1 (t : ℝ) : Point :=
  if t ≤ 1 then t • circlePoint 0 else circlePoint (-(t - 1))
noncomputable def base2 (t : ℝ) : Point :=
  if t ≤ 1 then t • circlePoint 0
  else if t ≤ 1 + y then circlePoint (t - 1)
  else if t ≤ 2 + y then (2 + y - t) • circlePoint y
  else min (t - 2 - y) 1 • circlePoint qAngle
noncomputable def baseline (i : Fin 3) (t : ℝ) : Point :=
  if i = 0 then base0 t else if i = 1 then base1 t else base2 t
noncomputable def path (w : OneExit) (i : Fin 3) (t : ℝ) : Point :=
  if t ≤ discoveryTime w then baseline i t
  else TwoWireless.travel (baseline i (discoveryTime w)) w.exit.pos (t - discoveryTime w)
end MobilityMatters.Survey.EvacuationDisk.ThreeWireless
