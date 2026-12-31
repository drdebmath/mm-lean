module

public import MobilityMatters.Plane.Robots
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-!
# Mutual visibility: coordinates of a point of a horizontal segment

Shared helper of the fat-robot files `PivotsS1UpSight` (`us_seg`), `PhaseCertS2NoEntPreWin`
(`w_us_seg`) and `PhaseCertS2NoEntPreEnt` (`e_us_seg`), which kept three identical copies.

| source | Lean name | status |
|---|---|---|
| plane geometry: a point of the segment between `(a, Y + 1)` and `(b, Y + 1)` | `eus_seg` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.Shared

open MobilityMatters.Plane

/-- Coordinates of a point of the horizontal segment at height `Y + 1`. -/
theorem eus_seg (a b Y θ : ℝ) :
    (!₂[a, Y + 1] + θ • (!₂[b, Y + 1] - !₂[a, Y + 1]) : P) 0 = a + θ * (b - a) ∧
    (!₂[a, Y + 1] + θ • (!₂[b, Y + 1] - !₂[a, Y + 1]) : P) 1 = Y + 1 := by
  constructor
  · simp
  · simp

end MobilityMatters.Survey.MutualVisibility.Shared
