module

public import MobilityMatters.Assemble.Matter.Amoebot.Base

@[expose] public section

/-!
# Programmable matter: the axis `orientation`

The axis `orientation` of the model `programmable-matter` (survey ids `none`, `chirality`,
`direction`, `full`): what the particles agree about on the lattice.  Its meaning is a
condition on the local orientations the adversary gives the particles in a round.

Part of the split of the programmable-matter engine by assumption
(`ownscratch/assumption-split-matter/inventory.md`): the **axis** file defines what the engine
reads of the axis (the structure `Meaning`) and the properties of meanings that generic lemmas
use; each **value** has its own file, which imports this one.
-/

namespace MobilityMatters.Assemble.Matter.Assumptions.Model.Orientation

open MobilityMatters.Common
open MobilityMatters.Matter
open MobilityMatters.Problems
open MobilityMatters.Schedule
open MobilityMatters.Assemble.Matter

/-- What the engine reads of the orientation: the condition the local orientations of the
particles satisfy in every round. -/
structure Meaning where
  /-- the local orientations the axis allows -/
  holds : ∀ {ι : Type}, (ι → LocalOrientation) → Prop

/-- The orientation **allows aligned particles**: every particle labels the local direction `0`
as east and none is reflected.  Every value has it (`None.admitsAligned`, …); the old engine's
`orientation_const` of the leader-election proofs held "for every value of the axis". -/
def Meaning.AdmitsAligned (M : Meaning) : Prop :=
  ∀ {ι : Type}, M.holds (fun _ : ι => (⟨0, false⟩ : LocalOrientation))

/-- The orientation **allows every common chirality**: local orientations that agree on the
clockwise order (with any directions) are allowed.  The values `none` and `chirality` have it. -/
def Meaning.OfChirality (M : Meaning) : Prop :=
  ∀ {ι : Type} (adv : ι → LocalOrientation), CommonChirality adv → M.holds adv

end MobilityMatters.Assemble.Matter.Assumptions.Model.Orientation
