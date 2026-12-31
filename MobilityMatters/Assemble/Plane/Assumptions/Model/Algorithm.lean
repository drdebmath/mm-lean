module

public import MobilityMatters.Assemble.Plane.Core

@[expose] public section

/-!
# The algorithm axis of the model `mobile-robots-in-the-plane`

The **meaning** of the randomness of an algorithm: the constraint on a program (a deterministic program does not read its state, `StateBlind`), which every program that does not read its state meets.

The value files are `Algorithm/{Deterministic,Randomized}.lean`.  Part of the split of the plane engine by assumption
(13 Nov 2026).
-/

namespace MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm

open MobilityMatters.AtlasAxis
open MobilityMatters.Common
open MobilityMatters.Schedule
open MobilityMatters.Formalization
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane

noncomputable section

/-- The **meaning** of a value of the axis. -/
structure Meaning where
  /-- the constraint on a program -/
  holds : ∀ {axes : PlaneAxes} {k : ℕ}, PlaneAlgo axes k → Prop
  /-- a program that does not read its state meets the constraint (Stage C2: the idle program of
  the team-from-instance builder is admitted) -/
  holds_of_stateBlind : ∀ {axes : PlaneAxes} {k : ℕ} (alg : PlaneAlgo axes k),
    StateBlind (PlaneAlgo.system axes alg) (PlaneAlgo.algorithm axes alg) → holds alg

end

end MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm
