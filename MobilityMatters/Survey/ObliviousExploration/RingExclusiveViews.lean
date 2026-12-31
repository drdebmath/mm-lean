module

public import MobilityMatters.Survey.ObliviousExploration.SourceOperational

@[expose] public section

/-!
# Multiplicity readings at exclusive ring configurations

This is a local fact about the assembled ring system's node observations. It
neither identifies arbitrary algorithms across modes nor establishes any
asynchronous or continuous-edge safety property.
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingExclusiveViews

open MobilityMatters.Assemble.GraphRobots
open MobilityMatters.Common
open MobilityMatters.Schedule

/-- Node-injectivity bounds the actual count at every node by one. -/
theorem ringCount_le_one {n k : ℕ} (pos : Fin k → ZMod n)
    (hinj : Function.Injective pos) (y : ZMod n) : ringCount pos y ≤ 1 := by
  apply Finset.card_le_one_iff.mpr
  intro a b ha hb
  apply hinj
  exact (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm

/-- All multiplicity modes yield the same actual look for the same frame,
observer, and node-injective configuration. -/
theorem look_eq_of_injective {n k : ℕ} (d e : Multiplicity)
    (frame : Fin k → Bool) (c : Fin k → ZMod n × Unit)
    (hinj : Function.Injective (fun j => (c j).1)) (i : Fin k) :
    (obliviousRingSystem n k d).look frame c i =
      (obliviousRingSystem n k e).look frame c i := by
  funext x
  have h := ringCount_le_one (fun j => (c j).1) hinj
    ((c i).1 + ringSign n (frame i) * x)
  cases d <;> cases e <;>
    simp [obliviousRingSystem, multiplicityReading, min_eq_left h,
      min_eq_left (le_trans h (by decide : 1 ≤ 2))]

/-- A fixed program therefore chooses the same local action on these looks.
This is not a claim about executions or independently chosen programs. -/
theorem same_program_choice {n : ℕ} (p : ObliviousRingProgram)
    (d e : Multiplicity) (frame : Fin p.robots → Bool)
    (c : Fin p.robots → ZMod n × Unit)
    (hinj : Function.Injective (fun j => (c j).1)) (i : Fin p.robots) :
    p.compute n ((obliviousRingSystem n p.robots d).look frame c i) =
      p.compute n ((obliviousRingSystem n p.robots e).look frame c i) := by
  rw [look_eq_of_injective d e frame c hinj i]

/-- The native atomic round agrees in all components, including the unit light
and unit private state. The active set and local frames are shared. -/
theorem step_eq_of_injective {n : ℕ} (p : ObliviousRingProgram)
    (d e : Multiplicity) (active : Set (Fin p.robots))
    (frame : Fin p.robots → Bool)
    (c : Configuration (obliviousRingSystem n p.robots d) Unit)
    (hinj : Function.Injective (fun i => (c i).1.1)) :
    step (obliviousRingSystem n p.robots d) (p.toAlgorithm n d) active frame c =
      step (obliviousRingSystem n p.robots e) (p.toAlgorithm n e) active frame c := by
  funext i
  by_cases hi : i ∈ active
  · simp only [step, hi, ↓reduceIte, ObliviousRingProgram.toAlgorithm]
    rw [look_eq_of_injective d e frame (fun j => (c j).1) hinj i]
    rfl
  · simp [step, hi]

/-- Coupling of ordinary atomic-round executions, from the first mode to the
second. Only the first execution is assumed node-injective at every round; the
other then has exactly the same configurations. No fairness is required. -/
theorem execution_coupling {n : ℕ} (p : ObliviousRingProgram)
    (d e : Multiplicity)
    (a : Execution (obliviousRingSystem n p.robots d) (p.toAlgorithm n d))
    (b : Execution (obliviousRingSystem n p.robots e) (p.toAlgorithm n e))
    (h0 : a.conf 0 = b.conf 0) (hs : a.sched = b.sched) (hf : a.adv = b.adv)
    (hinj : ∀ t, Function.Injective (fun i => (a.conf t i).1.1)) :
    a.conf = b.conf := by
  funext t
  induction t with
  | zero => exact h0
  | succ t ih =>
    rw [a.step_eq t, b.step_eq t, ← hs, ← hf, ← ih]
    exact step_eq_of_injective p d e (a.sched t) (a.adv t) (a.conf t) (hinj t)

/-- Construct the strong-mode execution from the target execution's initial
configuration, schedule and frames. No safety assumption is used here. -/
noncomputable def matchingStrongExecution {n : ℕ} (p : ObliviousRingProgram) (d : Multiplicity)
    (b : Execution (obliviousRingSystem n p.robots d) (p.toAlgorithm n d)) :
    Execution (obliviousRingSystem n p.robots .strong) (p.toAlgorithm n .strong) where
  conf := fun t => Nat.rec (b.conf 0)
    (fun t c => step (obliviousRingSystem n p.robots .strong)
      (p.toAlgorithm n .strong) (b.sched t) (b.adv t) c) t
  sched := b.sched
  adv := b.adv
  step_eq := fun _ => rfl

/-- For the same oblivious program and instance, source exclusive-perpetual
round correctness under strong multiplicity implies correctness under any
multiplicity, for the very same scheduler predicate. Safety is obtained from
the strong task, not imposed on target executions. -/
theorem sourceRoundTask_of_strong (p : ObliviousRingProgram)
    (w : ObliviousRingInstance) (d : Multiplicity)
    (scheduler : RoundSchedule (Fin p.robots) → Prop)
    (h : SourceOperational.SourceRoundTask p w .strong scheduler .exclusivePerpetual) :
    SourceOperational.SourceRoundTask p w d scheduler .exclusivePerpetual := by
  intro pos hp b hb hs
  let a := matchingStrongExecution p d b
  have ha0 : a.conf 0 = initialConfiguration (obliviousRingSystem w.n p.robots .strong)
      (p.toAlgorithm w.n .strong) pos := by
    exact hb
  have hg := h pos hp a ha0 hs
  have hinj : ∀ t, Function.Injective (fun i => (a.conf t i).1.1) := hg.2.1
  have hc : a.conf = b.conf := execution_coupling p .strong d a b rfl rfl rfl hinj
  change SourceOperational.Goal .exclusivePerpetual b.conf
  rw [← hc]
  exact hg

/-- Three robots at one node separate all three readings, at the observer's
own node, on a three-node ring. -/
theorem tower_readings :
    let c : Fin 3 → ZMod 3 × Unit := fun _ => (0, ())
    let frame : Fin 3 → Bool := fun _ => true
    (obliviousRingSystem 3 3 .none).look frame c 0 0 = 1 ∧
    (obliviousRingSystem 3 3 .weak).look frame c 0 0 = 2 ∧
    (obliviousRingSystem 3 3 .strong).look frame c 0 0 = 3 := by
  decide

end MobilityMatters.Survey.ObliviousExploration.RingExclusiveViews
