module

public import MobilityMatters.Survey.ObliviousExploration.Models.RingRandomizedSsync
public import MobilityMatters.Variants.ObliviousExploration.FiveSixNode

@[expose] public section

/-!
# `ring-randomized-ssync`: the generated model is not degenerate (hub task #829)

Sanity facts of the routed model `Models.model_ring_randomized_ssync`
(`Assemble/GraphRobots/RingRandomized.lean`), on the six-node ring:

| Fact | Lean | Status |
|---|---|---|
| a solver: the five-robot program of `FiveSixNode`, read through the weak view `min (v x) 2` and run coin-blind, explores ring 6 and stops with probability 1 | `met` | PROVED |
| a failing algorithm on the same ring: every one-robot program (`RingRandomized.one_robot_fails`) | `fails_ring6`, `one_robot_fails_model` | PROVED |

The solver is deterministic, so it says nothing about [Devismes2013Probabilistic] Thm 3 or
[Devismes2010Small] Thm 5 (rows WITHHELD); `one_robot_fails_model` is the case `k = 1` of the
lower-bound row (RR-6838 Thm 2 p. 11 / Cor 2 p. 15), whose cases `k = 2, 3` are not formalised,
so the row stays STATED ONLY.
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRandomizedSsyncSanity

open MobilityMatters.Common MobilityMatters.Schedule MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphRobots
open MobilityMatters.Assemble.GraphRobots.RingRandomized
open MobilityMatters.Variants.ObliviousExploration

/-- The five-robot program of `FiveSixNode` with the exact view, read through the weak one. -/
noncomputable abbrev fiveSixStrong : ObliviousRingProgram where
  robots := 5
  initPos := fun _ _ _ => 0
  compute := fun n v => FiveSixNode.program.compute n (fun x => min (v x) 2)

/-- A round of the exact-view program is a round of the weak-view one. -/
theorem step_weak (A : Set (Fin 5)) (adv : Fin 5 → Bool)
    (c : Configuration (DetSystem fiveSixStrong 6) Unit) :
    step (DetSystem fiveSixStrong 6) (detAlg fiveSixStrong 6) A adv c =
      step (obliviousRingSystem 6 5 .weak) (FiveSixNode.program.toAlgorithm 6 .weak) A adv c := by
  funext i
  unfold step
  by_cases hi : i ∈ A
  · have hm : ∀ s : RingStep, (DetSystem fiveSixStrong 6).move adv (fun j => (c j).1) i s =
        (obliviousRingSystem 6 5 .weak).move adv (fun j => (c j).1) i s := by
      intro s
      cases s <;> rfl
    exact (ite_eq_left_of_eq_true _ _ (eq_true hi)).trans ((congrArg (fun x => ((x, ()), ())) (hm _)).trans (ite_eq_left_of_eq_true _ _ (eq_true hi)).symm)
  · exact (ite_eq_right_of_eq_false _ _ (eq_false hi)).trans (ite_eq_right_of_eq_false _ _ (eq_false hi)).symm

/-- The exact-view program solves ring 6 on every fair SSYNC execution. -/
theorem detSolves_ring6 : DetSolves fiveSixStrong ⟨6, by omega⟩ := by
  intro c₀ hc₀ e h0 hs
  let e' : Execution (obliviousRingSystem 6 5 .weak) (FiveSixNode.program.toAlgorithm 6 .weak) :=
    ⟨e.conf, e.sched, e.adv, fun t => (e.step_eq t).trans (step_weak _ _ _)⟩
  obtain ⟨hvis, T, hT⟩ := FiveSixNode.every_fair_execution c₀ hc₀ e' h0 hs.2
  refine ⟨fun v => ?_, T, fun t ht => ?_⟩
  · obtain ⟨t, r, hr⟩ := hvis v
    exact ⟨t, r, hr⟩
  · funext i
    exact congrArg (fun c => (c i).1.1) (hT t ht)

/-- **The routed model is met**: an admitted program explores ring 6 and stops with
probability 1. -/
theorem met : QuestionOn.Met Models.model_ring_randomized_ssync (fun _ => True) :=
  ⟨ofDeterministic fiveSixStrong, ⟨6, by omega⟩, by change 0 < 5 ∧ 5 < 6; omega, trivial,
    (solves_ofDeterministic_iff _ _).2 detSolves_ring6⟩

/-- **One robot never suffices** in the routed model (the case `k = 1` of the lower bound). -/
theorem one_robot_fails_model (p : Models.model_ring_randomized_ssync.Algo)
    (w : Models.model_ring_randomized_ssync.World)
    (hp : Models.model_ring_randomized_ssync.agents p = 1) :
    ¬ Models.model_ring_randomized_ssync.Solves p w :=
  one_robot_fails p hp w

/-- A one-robot program that never moves. -/
def idleOne : RandRingProgram where
  robots := 1
  compute := fun _ _ _ => .stay
  measurableSet_compute := fun _ _ _ => MeasurableSet.const _

/-- **A failing algorithm on the same ring**: the one-robot program is admitted on ring 6 and
does not solve it. -/
theorem fails_ring6 :
    Models.model_ring_randomized_ssync.admits idleOne ⟨6, by omega⟩ ∧
      ¬ Models.model_ring_randomized_ssync.Solves idleOne ⟨6, by omega⟩ :=
  ⟨by change 0 < 1 ∧ 1 < 6; omega, one_robot_fails _ rfl _⟩

end MobilityMatters.Survey.ObliviousExploration.RingRandomizedSsyncSanity
