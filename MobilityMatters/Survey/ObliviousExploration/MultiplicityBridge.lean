module

public import MobilityMatters.Survey.ObliviousExploration.SourceOperational

@[expose] public section

/-!
# Operational weak-to-strong multiplicity simulation on rings

The source algorithms use weak multiplicity, whereas several native
impossibilities allow exact counts. A weak-view algorithm is implemented in
the stronger interface by applying the existing `multiplicityReading .weak`
to every count. The two actual round transitions are equal, including arbitrary
private state, initialization, frames, activation subsets and collisions.

Thus a counterexecution constructed against the upgraded algorithm transfers
back to the weaker source interface. This is a direction-correct operational
bridge, not an assumption that the two observation capabilities coincide.
-/

namespace MobilityMatters.Survey.ObliviousExploration.MultiplicityBridge

open MobilityMatters.Common MobilityMatters.Assemble.GraphRobots
open MobilityMatters.Survey.ObliviousExploration.SourceOperational

def weakView {n : ℕ} (v : RingView n) : RingView n :=
  fun x => multiplicityReading .weak (v x)

/-- Extend a weak-view program to exact-count inputs by erasing extra counts.
State and lights are the same types; no persistent memory is added. -/
def upgrade {n k : ℕ} {S : Type*}
    (alg : Algorithm (obliviousRingSystem n k .weak) S) :
    Algorithm (obliviousRingSystem n k .strong) S where
  init := alg.init
  initLight := alg.initLight
  compute := fun s v => alg.compute s (weakView v)

/-- Equality of actual initialized configurations, not merely abstract view maps. -/
theorem initial_eq {n k : ℕ} {S : Type*}
    (alg : Algorithm (obliviousRingSystem n k .weak) S) (pos : Fin k → ZMod n) :
    initialConfiguration (obliviousRingSystem n k .weak) alg pos =
      initialConfiguration (obliviousRingSystem n k .strong) (upgrade alg) pos := rfl

/-- The actual two transition functions agree for every configuration, even
with towers and simultaneous activations. -/
theorem step_eq {n k : ℕ} {S : Type*}
    (alg : Algorithm (obliviousRingSystem n k .weak) S)
    (active : Set (Fin k)) (adv : Fin k → Bool)
    (cfg : Configuration (obliviousRingSystem n k .weak) S) :
    step (obliviousRingSystem n k .weak) alg active adv cfg =
      step (obliviousRingSystem n k .strong) (upgrade alg) active adv cfg := rfl

/-- Preserve the complete execution rather than only its occupied supports. -/
def toWeakExecution {n k : ℕ} {S : Type*}
    (alg : Algorithm (obliviousRingSystem n k .weak) S)
    (e : Execution (obliviousRingSystem n k .strong) (upgrade alg)) :
    Execution (obliviousRingSystem n k .weak) alg where
  conf := e.conf
  sched := e.sched
  adv := e.adv
  step_eq := e.step_eq

/-- Full source round-goal transport includes safety as a postcondition.
The simulation never filters out the collisions used by a negative witness. -/
theorem roundGoal_iff {n k : ℕ} {S : Type*}
    (alg : Algorithm (obliviousRingSystem n k .weak) S)
    (e : Execution (obliviousRingSystem n k .strong) (upgrade alg)) (kind : SourceGoal) :
    RoundGoal kind (toWeakExecution alg e) ↔ RoundGoal kind e := Iff.rfl

/-- Source correctness against weak views entails correctness of the upgraded
program on exact counts, because every exact-count run is a source run after
erasing the excess observation information. -/
theorem task_upgrade {n k : ℕ} {S : Type*}
    (alg : Algorithm (obliviousRingSystem n k .weak) S)
    (scheduler : MobilityMatters.Schedule.RoundSchedule (Fin k) → Prop) (kind : SourceGoal)
    (h : AlgorithmRoundTask scheduler kind alg) :
    AlgorithmRoundTask scheduler kind (upgrade alg) := by
  intro pos hp e hi hs
  exact h pos hp (toWeakExecution alg e) hi hs

end MobilityMatters.Survey.ObliviousExploration.MultiplicityBridge
