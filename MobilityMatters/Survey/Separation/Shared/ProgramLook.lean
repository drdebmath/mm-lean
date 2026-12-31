module

public import MobilityMatters.Survey.Separation.AsyncModel

@[expose] public section

/-!
# One proof of `program_look` for the programs of `separation/async`

Hub task 7048.  The six programs of `Async/Program.lean`, `Async/Revised.lean`,
`Async/RevisedTwo.lean`, `Async/RevisedThree.lean`, `Async/RevisedFour.lean` and
`Async/RevisedFive.lean` each prove P1 for the *Look* of `modelAt δ` by the same argument: the
snapshot's own position is the robot's own position in its frame, its coloured view lists every
other robot (`unlimited`) with its colour as the image of the others under `F.toLocal`, and P1
for one frame (`program_frame`) then gives `worldDest` of the true positions.  This file states
that argument once for any destination `wd`; each file's `program_look` is a one-line application
with its own `worldDest` and `program_frame`.

Credits: statements and models are from tasks 6852 (Program), 6886 (Revised), 6990
(RevisedTwo), 6925 (RevisedThree), 7002 (RevisedFour) and 7013 (RevisedFive).

| source | Lean name | status |
|---|---|---|
| P1 for the *Look* of `modelAt δ`, for any `wd` with P1 for one frame | `program_look_of_dest` | PROVED |
| the six `program_look` theorems | `Async.program_look`, `Async.Revised.program_look`, `Async.Revised.Two.program_look`, `Async.Revised.Three.program_look`, `Async.Revised.Three.Four.program_look`, `Async.Revised.Three.Four.Five.program_look` | PROVED (applications) |
-/

namespace MobilityMatters.Survey.Separation.Shared

open MobilityMatters.Common
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Separation
open MobilityMatters.Survey.Separation.AsyncModel

noncomputable section

/-- **P1 for the *Look* of `modelAt δ`**, for a destination `wd` that satisfies P1 for one frame:
under every frame of the axes, the computed destination of robot `i` is `wd` of the configuration
of its *Look* (the other robots `O` listed with their colours, each in the robot's own frame). -/
theorem program_look_of_dest {m : ℕ}
    (wd : ℝ → P → Finset (P × Fin m) → P)
    {n : ℕ} (δ : ℝ) (adv : PlaneAdv n) (cfg : Fin n → P × Fin m) (i : Fin n)
    (O : Finset (P × Fin m))
    (hO : O = (Finset.univ.filter (· ≠ i)).image cfg)
    (hframe : (adv.frames i).toGlobal (wd 1 ((adv.frames i).toLocal (cfg i).1)
        (O.image (Prod.map (adv.frames i).toLocal id))) =
      wd ((adv.frames i).R 0 0) (cfg i).1 O) :
    (adv.frames i).toGlobal
      (wd 1
        (ColouredView.ofSnapshot ((colouredSystem (axesAt δ) n m).look adv cfg i)).own
        (ColouredView.ofSnapshot ((colouredSystem (axesAt δ) n m).look adv cfg i)).others) =
      wd ((adv.frames i).R 0 0) (cfg i).1 O := by
  rw [← hframe]
  congr 1
  show wd 1 ((adv.frames i).toLocal (cfg i).1) _ = _
  congr 1
  show Multiplicity.observe .none (visibleColoredRobots .unlimited (adv.frames i)
    (fun j => (cfg j).1) (fun j => (cfg j).2) i) = _
  rw [hO]
  ext q
  rw [Multiplicity.observe_none_mem]
  simp only [visibleColoredRobots, visibleRobots, Visibility.Sees, SeesUnlimited,
    Multiset.mem_map, Finset.mem_val, Finset.mem_filter, Finset.mem_univ, true_and, and_true,
    Finset.mem_image, Prod.map, id, exists_exists_and_eq_and, ne_eq]

end

end MobilityMatters.Survey.Separation.Shared
