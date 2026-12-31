module

public import MobilityMatters.Plane.LCM

@[expose] public section

/-!
# The sight of an opaque robot (engine split, hub task #4673)

`sightRobots`, `sightPositions` and `sightColoredRobots`, moved verbatim (same names, namespace
and definitions) from `Assemble/Plane/Core.lean`, which imports this file. They need only the
plane engine `Plane/LCM.lean`, so modules of the technique layer can use them without importing
the survey goal modules that `Core` imports.
-/

namespace MobilityMatters.Assemble.Plane

open MobilityMatters.Common
open MobilityMatters.Plane

noncomputable section

variable {n : ℕ}

open Classical in
/-- The robots that the robot `i` has **in sight**: those its visibility reaches
(`visibleRobots`) and that the sight relation does not hide. -/
def sightRobots (vis : Visibility) (sight : Config n → Fin n → Fin n → Prop)
    (c : Config n) (i : Fin n) : Finset (Fin n) :=
  (visibleRobots vis c i).filter (sight c i)

/-- The positions a robot has in sight, in the local coordinates of the frame `F`: its own
position and those of the robots in sight (the analogue of `visiblePositions`). -/
def sightPositions (vis : Visibility) (sight : Config n → Fin n → Fin n → Prop) (F : Frame)
    (c : Config n) (i : Fin n) : Multiset P :=
  F.toLocal (c i) ::ₘ (sightRobots vis sight c i).val.map fun j => F.toLocal (c j)

/-- The local position-colour pairs of the robots in sight (the analogue of
`visibleColoredRobots`); robot indices are erased. -/
def sightColoredRobots {L : Type} (vis : Visibility) (sight : Config n → Fin n → Fin n → Prop)
    (F : Frame) (cfg : Config n) (light : Fin n → L) (i : Fin n) : Multiset (P × L) :=
  (sightRobots vis sight cfg i).val.map fun j => (F.toLocal (cfg j), light j)

end

end MobilityMatters.Assemble.Plane
