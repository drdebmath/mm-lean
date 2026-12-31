module

public import MobilityMatters.Plane.LCM

@[expose] public section

/-!
# Shared proof of `program_frame` for the programs of `separation/async`

Hub task 6914.  The three programs of `Async/Program.lean`, `Async/Revised.lean` and
`Async/RevisedTwo.lean` each prove P1 for one frame `F` of the axes the same way: the destination in
local coordinates is `F.toLocal` of the destination of the plane (the equivariance `worldDest_map`
for the `AxisMap` of `F`), and `F.toGlobal` undoes `F.toLocal`.  That second half is this lemma, for
any destination function `wd`.

| source | Lean name | status |
|---|---|---|
| P1 for one frame, from the equivariance under `F.toLocal` | `program_frame_of_map` | PROVED |
-/

namespace MobilityMatters.Survey.Separation.Shared

open MobilityMatters.Plane

/-- If `wd` commutes with the change of coordinates `F.toLocal` (own right `F.R 0 0`), then
`F.toGlobal` of the local destination is the destination of the true positions. -/
theorem program_frame_of_map {m : ℕ} (wd : ℝ → P → Finset (P × Fin m) → P) (F : Frame) (own : P)
    (O : Finset (P × Fin m))
    (h : wd 1 (F.toLocal own) (O.image (Prod.map F.toLocal id)) =
      F.toLocal (wd (1 * F.R 0 0) own O)) :
    F.toGlobal (wd 1 (F.toLocal own) (O.image (Prod.map F.toLocal id))) =
      wd (F.R 0 0) own O := by
  rw [h, one_mul, Frame.toGlobal_toLocal]

end MobilityMatters.Survey.Separation.Shared
