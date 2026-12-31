module

public import MobilityMatters.Survey.ObliviousExploration.ExclusiveContracts
public import MobilityMatters.Survey.ObliviousExploration.PeriodicSafety

@[expose] public section

/-!
# Two robots cannot explore a ring exclusively and perpetually

Blin et al. (2010), Appendix B, Corollary 1: for every fixed ring with at
least three nodes, two robots cannot solve exclusive perpetual exploration
from every exclusive start. The proof below uses the actual native whole-ring
count view and transition engine, not the independent gap-word model.

The start places robots at 1 and -1. Opposite fixed frames make their actual
views identical and preserve reflected positions and equal private states.
If either robot reaches the reflection-axis node 0, both do and node safety
fails. Otherwise robot zero never visits that node and recurrence fails.
Safety is a goal, not an execution-selection hypothesis. Consequently this
proof does not use the old assembled environment, which filters collisions.

The source assumes oblivious robots; the native counterexecution also allows
arbitrary common private memory with uniform initialization. FSYNC executions
are fair and suffice against a scheduler whose allowed traces include FSYNC.
No claim about an arbitrary ASYNC implementation is made by this module.
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingSmallTeamsBridge

open MobilityMatters.Common MobilityMatters.Schedule
open MobilityMatters.Assemble.GraphRobots
open MobilityMatters.Survey.ObliviousExploration.ExclusiveContracts

variable {n : ℕ}

/-- The native placements of one reflected pair; robot indices remain hidden
from their local observations. -/
def pairPositions (p : ZMod n) (i : Fin 2) : ZMod n := if i = 0 then p else -p

/-- Opposite fixed local frames are allowed without common chirality. -/
def pairFrames (i : Fin 2) : Bool := if i = 0 then true else false

/-- Exact count of the two endpoints, including the possible collision p=-p. -/
theorem pair_count (p y : ZMod n) :
    ringCount (pairPositions p) y =
      (if p = y then 1 else 0) + (if -p = y then 1 else 0) := by
  classical
  calc
    ringCount (pairPositions p) y =
        ∑ i : Fin 2, if pairPositions p i = y then 1 else 0 := by
      symm
      exact Finset.sum_boole _ _
    _ = _ := by simp only [Fin.sum_univ_two, pairPositions]; simp

/-- Reflection preserves the exact native count, including multiplicities. -/
theorem pair_count_neg (p y : ZMod n) :
    ringCount (pairPositions p) (-y) = ringCount (pairPositions p) y := by
  have hleft : p = -y ↔ -p = y := by
    constructor
    · intro h
      simpa using congrArg Neg.neg h
    · intro h
      simpa using congrArg Neg.neg h
  have hright : -p = -y ↔ p = y := neg_inj
  simp only [pair_count, hleft, hright]
  exact Nat.add_comm _ _

/-- The actual common whole-ring view when the pair is at p and -p. -/
def pairView (p : ZMod n) : RingView n :=
  fun x => ringCount (pairPositions p) (p + x)

theorem pair_look (p : ZMod n) (light : Unit) (i : Fin 2) :
    (obliviousRingSystem n 2 .strong).look pairFrames
      (fun j => (pairPositions p j, light)) i = pairView p := by
  fin_cases i
  · funext x
    change ringCount (pairPositions p) (p + 1 * x) =
      ringCount (pairPositions p) (p + x)
    rw [one_mul]
  · funext x
    change ringCount (pairPositions p) (-p + (-1) * x) =
      ringCount (pairPositions p) (p + x)
    rw [show -p + (-1) * x = -(p + x) by ring]
    exact pair_count_neg p (p + x)

/-- Displacement of robot zero in its fixed positive frame. -/
def advance (p : ZMod n) : RingStep → ZMod n
  | .stay => p
  | .forward => p + 1
  | .backward => p - 1

/-- Equal actions in opposite frames give reflected next positions. -/
theorem pair_move (p : ZMod n) (light : Unit) (a : RingStep) (i : Fin 2) :
    (obliviousRingSystem n 2 .strong).move pairFrames
      (fun j => (pairPositions p j, light)) i a = pairPositions (advance p a) i := by
  fin_cases i <;> cases a <;>
    simp [obliviousRingSystem, pairFrames, pairPositions, ringSign, advance] <;> ring

variable {S : Type*}

/-- The common private state is updated by the actual program on its actual
view. This controller does not assume memorylessness. -/
def controller (alg : Algorithm (obliviousRingSystem n 2 .strong) S) : ℕ → ZMod n × S
  | 0 => (1, alg.init)
  | t + 1 =>
    let old := controller alg t
    let out := alg.compute old.2 (pairView old.1)
    (advance old.1 out.2.2, out.1)

def pairConfiguration (p : ZMod n) (q : S) (light : Unit) :
    Configuration (obliviousRingSystem n 2 .strong) S :=
  fun i => ((pairPositions p i, light), q)

theorem pairConfiguration_step (alg : Algorithm (obliviousRingSystem n 2 .strong) S)
    (p : ZMod n) (q : S) :
    step (obliviousRingSystem n 2 .strong) alg Set.univ pairFrames
      (pairConfiguration p q alg.initLight) =
      pairConfiguration (advance p (alg.compute q (pairView p)).2.2)
        (alg.compute q (pairView p)).1 alg.initLight := by
  funext i
  have hlook := pair_look p alg.initLight i
  simp only [step, Set.mem_univ, ite_true]
  change ((_, _), _) = ((_, _), _)
  rw [show (obliviousRingSystem n 2 .strong).look pairFrames
      (fun j => (pairConfiguration p q alg.initLight j).1) i = pairView p from hlook]
  apply Prod.ext
  · apply Prod.ext
    · exact pair_move p alg.initLight (alg.compute q (pairView p)).2.2 i
    · exact @Subsingleton.elim Unit inferInstance _ _
  · rfl

/-- An initialized actual FSYNC execution for every common private-memory
program, with the mirrored frame fixed throughout the execution. -/
def execution (alg : Algorithm (obliviousRingSystem n 2 .strong) S) :
    Execution (obliviousRingSystem n 2 .strong) alg where
  conf := fun t => pairConfiguration (controller alg t).1 (controller alg t).2 alg.initLight
  sched := fun _ => Set.univ
  adv := fun _ => pairFrames
  step_eq := by
    intro t
    exact (pairConfiguration_step alg (controller alg t).1 (controller alg t).2).symm

@[simp] theorem execution_initial (alg : Algorithm (obliviousRingSystem n 2 .strong) S) :
    (execution alg).conf 0 =
      initialConfiguration (obliviousRingSystem n 2 .strong) alg (pairPositions 1) := rfl

theorem execution_fsync (alg : Algorithm (obliviousRingSystem n 2 .strong) S) :
    IsFSync (execution alg).sched := fun _ => rfl

theorem execution_fair (alg : Algorithm (obliviousRingSystem n 2 .strong) S) :
    (execution alg).sched.Fair := by
  intro i t
  exact ⟨t, le_rfl, Set.mem_univ i⟩

theorem pair_start_injective (hn : 3 ≤ n) :
    Function.Injective (pairPositions (1 : ZMod n)) := by
  have hne : (1 : ZMod n) ≠ -1 := by
    intro he
    apply PeriodicSafety.two_ne_zero n hn
    calc
      (2 : ZMod n) = 1 + 1 := by ring
      _ = -1 + 1 := congrArg (fun x : ZMod n => x + 1) he
      _ = 0 := neg_add_cancel 1
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    simp [pairPositions] at hij ⊢
  · exact (hne hij).elim
  · exact (hne hij.symm).elim

/-- A reflected pair can visit axis node zero only by colliding. -/
theorem axis_collision (alg : Algorithm (obliviousRingSystem n 2 .strong) S)
    (t : ℕ) (hzero : ((execution alg).conf t 0).1.1 = (0 : ZMod n)) :
    ((execution alg).conf t 0).1.1 = ((execution alg).conf t 1).1.1 := by
  change (controller alg t).1 = -(controller alg t).1
  change (controller alg t).1 = (0 : ZMod n) at hzero
  rw [hzero, neg_zero]

/-- Failure of the source goal is proved without assuming the run stays safe.
Goal safety itself rules out an axis visit; recurrence then forces one. -/
theorem execution_not_source_goal (alg : Algorithm (obliviousRingSystem n 2 .strong) S) :
    ¬ ExclusivePerpetualGoal (execution alg).conf (SourceExclusive (execution alg)) := by
  intro hgoal
  obtain ⟨t, _ht, hon⟩ := hgoal.1 (0 : Fin 2) (0 : ZMod n) 0
  have hpos : ((execution alg).conf t 0).1.1 = (0 : ZMod n) := hon
  have heq := axis_collision alg t hpos
  have hi : (0 : Fin 2) = 1 := hgoal.2.1 t heq
  exact (by decide : (0 : Fin 2) ≠ 1) hi

/-- Fixed-size two-robot source impossibility, including an admitted tower-free
start and a fully specified initialized fair FSYNC counterexecution. -/
theorem source_two_robot_counterexample (hn : 3 ≤ n)
    (alg : Algorithm (obliviousRingSystem n 2 .strong) S) :
    ∃ start : Fin 2 → ZMod n, Function.Injective start ∧
      ∃ e : Execution (obliviousRingSystem n 2 .strong) alg,
        e.conf 0 = initialConfiguration (obliviousRingSystem n 2 .strong) alg start ∧
        IsFSync e.sched ∧ e.sched.Fair ∧
        ¬ ExclusivePerpetualGoal e.conf (SourceExclusive e) :=
  ⟨pairPositions 1, pair_start_injective hn, execution alg,
    execution_initial alg, execution_fsync alg, execution_fair alg,
    execution_not_source_goal alg⟩

end MobilityMatters.Survey.ObliviousExploration.RingSmallTeamsBridge
