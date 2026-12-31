module

public import MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Topology.RingWholeView.System

@[expose] public section

/-! A shared-state adversary controller; equal views will be discharged by native geometry. -/
namespace MobilityMatters.Survey.ObliviousExploration.PeriodicControl
open MobilityMatters.Assemble.GraphRobots

/-- All robots occupy one of two translated copies of the same configuration. -/
def offset (n : ℕ) (phase : Bool) : ZMod n := if phase then 1 else 0

/-- Toggle only when a move actually occurs, allowing arbitrary persistent memory. -/
def nextPhase (phase : Bool) : RingStep → Bool
  | .stay => phase
  | .forward => !phase
  | .backward => !phase

/-- Choose the local frame so the actual displacement toggles zero/one. -/
def orientation (phase : Bool) : RingStep → Bool
  | .stay => true
  | .forward => !phase
  | .backward => phase

variable {n k : ℕ} {S : Type*}

/-- The internal state shared by every robot after `t` rounds of the controller,
assuming every robot sees the fixed view `v` in every round. -/
def commonState (alg : Common.Algorithm
    (obliviousRingSystem n k .strong) S) (v : RingView n) : ℕ → S
  | 0 => alg.init
  | t + 1 => (alg.compute (commonState alg v t) v).1

/-- The action emitted in round `t` by the common-state controller. -/
def action (alg : Common.Algorithm
    (obliviousRingSystem n k .strong) S) (v : RingView n) (t : ℕ) : RingStep :=
  (alg.compute (commonState alg v t) v).2.2

/-- The shared geometric phase before round `t`. -/
def phase (alg : Common.Algorithm
    (obliviousRingSystem n k .strong) S) (v : RingView n) : ℕ → Bool
  | 0 => false
  | t + 1 => nextPhase (phase alg v t) (action alg v t)

/-- Positions, light, and internal state in the candidate execution. -/
def counterConfiguration (alg : Common.Algorithm
    (obliviousRingSystem n k .strong) S) (v : RingView n)
    (base : Fin k → ZMod n) (t : ℕ) :
    Common.Configuration (obliviousRingSystem n k .strong) S :=
  fun i => ((base i + offset n (phase alg v t), alg.initLight), commonState alg v t)

/-- The frame assigned to each robot in round `t`. -/
def frames (alg : Common.Algorithm
    (obliviousRingSystem n k .strong) S) (v : RingView n) (t : ℕ) : Fin k → Bool :=
  fun _ => orientation (phase alg v t) (action alg v t)

/-- For every command, the chosen frame moves the robot from the current translated
copy of its base node to the copy indexed by the next phase. -/
theorem move_to_next_offset (p : Bool) (a : RingStep) (b : ZMod n) (i : Fin k) :
    (obliviousRingSystem n k .strong).move (fun _ : Fin k => orientation p a)
      (fun _ => (b + offset n p, ())) i a =
        b + offset n (nextPhase p a) := by
  cases p <;> cases a <;> simp [obliviousRingSystem, offset, nextPhase, orientation,
    ringSign] <;> ring

/-- The candidate configuration is the prescribed initial configuration at time zero. -/
theorem counterConfiguration_zero (alg : Common.Algorithm
    (obliviousRingSystem n k .strong) S) (v : RingView n)
    (base : Fin k → ZMod n) :
    counterConfiguration alg v base 0 =
      Common.initialConfiguration (obliviousRingSystem n k .strong) alg base := by
  funext i
  simp [counterConfiguration, Common.initialConfiguration, commonState, phase, offset]

/-- One synchronous step realizes the controller recurrence, provided native views of
the candidate configuration agree with the fixed view `v`.  This explicit hypothesis
is intentionally left for the separate geometric argument. -/
theorem counterConfiguration_step
    (alg : Common.Algorithm (obliviousRingSystem n k .strong) S)
    (v : RingView n) (base : Fin k → ZMod n) (t : ℕ)
    (hlook : ∀ i, (obliviousRingSystem n k .strong).look (frames alg v t)
      (fun j => (counterConfiguration alg v base t j).1) i = v)
    :
    Common.step (obliviousRingSystem n k .strong) alg Set.univ (frames alg v t)
      (counterConfiguration alg v base t) = counterConfiguration alg v base (t + 1) := by
  funext i
  have hcalc : alg.compute (counterConfiguration alg v base t i).2
      ((obliviousRingSystem n k .strong).look (frames alg v t)
        (fun j => (counterConfiguration alg v base t j).1) i) =
      alg.compute (commonState alg v t) v := by
    rw [hlook i]
    rfl
  simp only [Common.step, Set.mem_univ, ite_true, hcalc]
  apply Prod.ext
  · apply Prod.ext
    · change (obliviousRingSystem n k .strong).move
          (fun _ : Fin k => orientation (phase alg v t) (action alg v t))
          (fun _ => (base i + offset n (phase alg v t), ())) i (action alg v t) =
        base i + offset n (nextPhase (phase alg v t) (action alg v t))
      exact move_to_next_offset _ _ _ i
    · change (alg.compute (commonState alg v t) v).2.1 = alg.initLight
      exact @Subsingleton.elim Unit inferInstance _ _
  · rfl

end MobilityMatters.Survey.ObliviousExploration.PeriodicControl
