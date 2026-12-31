module

public import MobilityMatters.Assemble.Matter.Amoebot.Base

@[expose] public section

/-!
# Programmable matter: the axis `movement`

The axis `movement` of the family `leader-election-amoebots` (survey ids `stationary`,
`moving`): whether the particles may move at all.  The engine reads it for every amoebot
family (the generator gives the other families `moving`).  Its meaning is a correctness
condition on the shapes of the particles along a run.

Part of the split of the programmable-matter engine by assumption
(`ownscratch/assumption-split-matter/inventory.md`): the **axis** file defines what the engine
reads of the axis (the structure `Meaning`) and the properties of meanings that generic lemmas
use; each **value** has its own file, which imports this one.
-/

namespace MobilityMatters.Assemble.Matter.Assumptions.Family.LeaderElectionAmoebots.Movement

open MobilityMatters.Common
open MobilityMatters.Matter
open MobilityMatters.Problems
open MobilityMatters.Schedule
open MobilityMatters.Assemble.Matter

/-- What the engine reads of the movement: the condition on the shapes of the particles. -/
structure Meaning where
  /-- the runs of shapes the axis accepts -/
  holds : ∀ {ι : Type}, (ℕ → ι → Amp) → Prop

/-- **Every run is accepted**.  The value `moving` has it. -/
def Meaning.Free (M : Meaning) : Prop := ∀ {ι : Type} (occ : ℕ → ι → Amp), M.holds occ

/-- An accepted run **never moves a particle**.  The value `stationary` has it. -/
def Meaning.Pins (M : Meaning) : Prop :=
  ∀ {ι : Type} (occ : ℕ → ι → Amp), M.holds occ → ∀ t p, occ t p = occ 0 p

end MobilityMatters.Assemble.Matter.Assumptions.Family.LeaderElectionAmoebots.Movement
