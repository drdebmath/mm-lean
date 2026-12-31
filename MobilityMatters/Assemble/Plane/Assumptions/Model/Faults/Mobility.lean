module

public import MobilityMatters.Assemble.Plane.Assumptions.Model.Faults

@[expose] public section

/-!
# Faults `mobility`

Mobility faults (hub task 350, [Pramanick2025Mobility] §2; [Poudel2021FaultTolerant]): up to the
budget (`crashBudget`: the variant's fixed budget, or every budget below the team size) robots lose
the ability to move at adversarial times.  A faulty robot keeps looking, computing and setting its
light and its state as the algorithm prescribes, it is not told that it is faulty, and it stays
visible where it is.  A goal on the correct robots is read for every fault witness of the run.

**Round runs** (this file): a faulty robot follows the engine step until its fault round; from that
round on it is *stuck*: it ends every round with the light and the state the step gives it, at the
position it held at the round's start (`StuckStep`).  A fault therefore takes effect at a round
boundary: a move of the fault round is not made at all.

**Event runs** (`Assemble/Plane/MobilityFault.lean`, `EState.mrun`): a faulty robot's `progress`
events do nothing and its `arrive` ends the move where it is.  The composed models read them through
the mobility builder `Compose.composeMobilityT` (`Assemble/Plane/MobilityCompose.lean`); the event
branch of the plain builders (`Compose.compose`, `composeT`) reads crash data, which is **not** this
fault model, so a variant with `faults = mobility` and event runs must be built with the mobility
builder.

The survey's assumption: `site/assumptions/a/mobile-robots-in-the-plane--faults--mobility.html`.
-/

namespace MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.Mobility

open MobilityMatters.AtlasAxis
open MobilityMatters.Common
open MobilityMatters.Schedule
open MobilityMatters.Formalization
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane

noncomputable section

variable {ι : Type*} {sys : System ι} {S : Type*} {alg : Algorithm sys S}

/-- Robot `i` is **stuck** in round `t` of a round run: it ends the round with the light and the
state the engine step gives it, at the position it held at the start of the round. -/
def StuckStep (e : RelaxedExecution sys alg) (t : ℕ) (i : ι) : Prop :=
  e.conf (t + 1) i =
    (((e.conf t i).1.1, (step sys alg (e.sched t) (e.adv t) (e.conf t) i).1.2),
      (step sys alg (e.sched t) (e.adv t) (e.conf t) i).2)

/-- The **mobility-fault data** of a round run: the faulty robots and their fault rounds; a robot
follows the engine step unless it is faulty and its fault round has come, and then it is stuck. -/
structure RoundData (e : RelaxedExecution sys alg) where
  /-- the robots that lose their mobility -/
  faulty : Set ι
  /-- the round from which a faulty robot cannot move -/
  faultAt : ι → ℕ
  /-- a robot that is not (yet) immobile follows the algorithm -/
  follows : ∀ t i, ¬ (i ∈ faulty ∧ faultAt i ≤ t) → e.FollowsStep t i
  /-- an immobile robot is stuck -/
  stuck : ∀ t i, i ∈ faulty → faultAt i ≤ t → StuckStep e t i

/-- **Mobility faults** on a round run: at most `f` robots lose their mobility. -/
def MobilityFaults (f : ℕ) (e : RelaxedExecution sys alg) : Prop :=
  ∃ d : RoundData e, AtMostFaulty f d.faulty

/-- A faulty robot never changes its position after its fault round. -/
theorem RoundData.pos_frozen {e : RelaxedExecution sys alg} (d : RoundData e) {i : ι}
    (hi : i ∈ d.faulty) {t : ℕ} (ht : d.faultAt i ≤ t) :
    (e.conf (t + 1) i).1.1 = (e.conf t i).1.1 := by
  rw [d.stuck t i hi ht]

/-- Without faulty robots the run follows the algorithm. -/
theorem RoundData.follows_of_empty {e : RelaxedExecution sys alg} (d : RoundData e)
    (h : d.faulty = ∅) (t : ℕ) (i : ι) : e.FollowsStep t i :=
  d.follows t i (by rw [h]; simp)

/-- **Faults `mobility`**. -/
def meaning : Meaning where
  budget := crashBudget
  holds := fun b e => MobilityFaults b e
  ifNone := fun _ b => b
  correctly := @fun axes k _ e Q _ => ∀ d : RoundData e,
    AtMostFaulty (crashBudget axes k) d.faulty → Q (correctRobots d.faulty)
  isCrash := (PlaneFaults.mobility = .crash)

/-- The plain reading of the crash guard: mobility faults are not crashes. -/
theorem isCrash_iff : meaning.isCrash ↔ False := by
  simp [meaning]

end

end MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.Mobility
