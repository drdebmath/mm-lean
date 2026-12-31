module

public import MobilityMatters.Survey.ObliviousExploration.SerialBatchAdapter
public import MobilityMatters.Survey.ObliviousExploration.RingAsyncImpossibilities
public import MobilityMatters.Formalization.SourceScopes

@[expose] public section

/-!
# Scoped serial-event ASYNC model

The native oblivious program receives the ring size as a compute parameter and
an n-indexed full-ring view. Starts are arbitrary and tower-free. AllowedAsync
quantifies over serial event schedules; exclusivity is a postcondition, not a
schedule filter. The three non-agent resource measures and team are placeholders.
This is not the legacy generated survey obligation, a reverse simulation of
simultaneous batches, continuous edge occupancy, or a source-fidelity claim.
No colour, time or memory bound is asserted; admission excludes zero robots but
does not exclude rings divisible by three. The three-robot upper witness is only
on an allowed instance in the nondivisible world class. The unscoped
Framework.Claim can be vacuous because of the placeholder resource measures. No external paper result, continuous-motion result,
simultaneous-event reverse simulation, or unrestricted all-ring claim is made.
The results reuse existing proofs. The assumption strings below are provenance
labels, not fidelity certificates; the native definitions and typed theorems
are authoritative.
-/

namespace MobilityMatters.Survey.ObliviousExploration.SerialAsyncScopedModel

open MobilityMatters.Common MobilityMatters.Common.Async
open MobilityMatters.Assemble.GraphRobots MobilityMatters.Formalization

def model (d : Multiplicity) : Model where
  assumptions := [("graph", "ring"), ("scheduler", "allowed serial ASYNC events"),
    ("start", "arbitrary tower-free"), ("safety", "postcondition"),
    ("program", "native oblivious, n-indexed full-ring view, n-dependent compute"),
    ("admission", "n >= 3; 0 < robots < n"),
    ("multiplicity", "none: min count 1; weak: min count 2; strong: count"),
    ("view", "n-indexed full ring; adversarial per-robot orientation"),
    ("memory", "common oblivious Unit state and Unit light"),
    ("frames", "each Move retains its robot's last Look frame"),
    ("events", "serial; ordered; starts with Look; fair"),
    ("exclusive goal", "discrete node injectivity and no opposite exchanges"),
    ("measures", "team colours bits time placeholders, not resource bounds")]
  World := ObliviousRingInstance
  Algo := ObliviousRingProgram
  goal := fun p w => SourceOperational.SourceAsyncTask .exclusivePerpetual p w d
  Solves := fun p w => SourceOperational.SourceAsyncTask .exclusivePerpetual p w d
  team := fun _ => 0
  size := ObliviousRingInstance.n
  edges := ObliviousRingInstance.n
  degree := fun _ => 2
  agents := ObliviousRingProgram.robots
  colours := fun _ => 0
  bits := fun _ _ => 0
  time := fun _ _ => 0
  admits := fun p w => 0 < p.robots ∧ p.robots < w.n

/-- Admission depends only on team size and ring size, not on the start. -/
theorem admits_iff (d : Multiplicity) (p : ObliviousRingProgram)
    (w : ObliviousRingInstance) :
    (model d).admits p w ↔ 0 < p.robots ∧ p.robots < w.n := Iff.rfl

/-- The lower ring-size bound is carried by the actual world type. -/
theorem admits_iff_with_ring_size (d : Multiplicity) (p : ObliviousRingProgram)
    (w : ObliviousRingInstance) :
    (model d).admits p w ↔ 3 ≤ w.n ∧ 0 < p.robots ∧ p.robots < w.n := by
  constructor
  · intro h
    exact ⟨w.hn, h⟩
  · intro h
    exact h.2

/-- Exactly the native universal task, with initialization and the actual event
contract; safety is part of the goal, not an admissibility hypothesis. -/
theorem solves_iff_all_initialized_allowed (d : Multiplicity)
    (p : ObliviousRingProgram) (w : ObliviousRingInstance) :
    (model d).Solves p w ↔
      ∀ pos : Fin p.robots → ZMod w.n, Function.Injective pos →
        ∀ e : AsyncExecution (obliviousRingSystem w.n p.robots d) (p.toAlgorithm w.n d),
          e.c₀ = initialConfiguration (obliviousRingSystem w.n p.robots d)
            (p.toAlgorithm w.n d) pos →
          SourceOperational.AllowedAsync e →
          SourceOperational.Goal .exclusivePerpetual e.conf := Iff.rfl

/-- The goal requires each robot to revisit each node arbitrarily late, as
well as node and opposite-exchange safety at discrete event boundaries. -/
theorem exclusive_goal_iff (d : Multiplicity) (p : ObliviousRingProgram)
    (w : ObliviousRingInstance)
    (e : AsyncExecution (obliviousRingSystem w.n p.robots d) (p.toAlgorithm w.n d)) :
    SourceOperational.Goal .exclusivePerpetual e.conf ↔
      (∀ i : Fin p.robots, ∀ v : ZMod w.n, ∀ t, ∃ u ≥ t, (e.conf u i).1.1 = v) ∧
      (∀ t, Function.Injective (fun i => (e.conf t i).1.1)) ∧
      (∀ t i j, i ≠ j →
        ¬ ((e.conf (t+1) i).1.1 = (e.conf t j).1.1 ∧
           (e.conf (t+1) j).1.1 = (e.conf t i).1.1)) := Iff.rfl

theorem zero_team_not_admitted (d : Multiplicity) (p : ObliviousRingProgram)
    (w : ObliviousRingInstance) (h : p.robots = 0) : ¬ (model d).admits p w := by
  intro hadm
  have hp := (admits_iff d p w).1 hadm |>.1
  omega

def worldClass (w : ObliviousRingInstance) : Prop := 10 ≤ w.n ∧ ¬ 3 ∣ w.n

def idle (k : ℕ) : ObliviousRingProgram where
  robots := k
  initPos := fun _ _ _ => 0
  compute := fun _ _ => .stay

/-- One program, selected independently of the world and multiplicity. -/
theorem uniform_three :
    ∃ p : ObliviousRingProgram, p.robots = 3 ∧
      ∀ d : Multiplicity, ∀ w, worldClass w → (model d).admits p w →
        (model d).Solves p w := by
  let p := MobilityMatters.Variants.ObliviousExploration.CorrectedThree.program
  refine ⟨p, rfl, ?_⟩
  intro d w hw _
  exact SerialBatchAdapter.correctedThree_algorithmAsyncTask hw.1 hw.2 d

/-- Existing one- and two-robot event obstructions on each admitted world. -/
theorem small_impossible (d : Multiplicity) (p : ObliviousRingProgram)
    (w : ObliviousRingInstance) (hadm : (model d).admits p w)
    (hle : p.robots ≤ 2) : ¬ (model d).Solves p w := by
  have hk : p.robots = 1 ∨ p.robots = 2 := by
    change 0 < p.robots ∧ p.robots < w.n at hadm
    omega
  change ¬ SourceOperational.AlgorithmAsyncTask .exclusivePerpetual (p.toAlgorithm w.n d)
  rcases hk with h | h
  · apply RingAsyncImpossibilities.periodic_impossible
    have hn := w.hn
    exact ⟨hn, by omega, by rw [h]; exact one_dvd _, by omega⟩
  · apply RingAsyncImpossibilities.even_team_impossible w.hn hadm.1
      (show Even p.robots by rw [h]; decide) hadm.2

theorem uniform_small_questionOn (d : Multiplicity) :
    QuestionOn (model d) worldClass (.atMost (fun _ => 2)) .finite .finite .finite := by
  rintro ⟨p, hbound, _, _, _, ⟨w, hadm, hw⟩, hsolve⟩
  exact small_impossible d p w hadm (hbound w) (hsolve w hadm hw)

/-- The lower bound uses every admitted ring world, not just worldClass. -/
theorem all_worlds_small_questionOn (d : Multiplicity) :
    QuestionOn (model d) (fun _ => True) (.atMost (fun _ => 2)) .finite .finite .finite := by
  rintro ⟨p, hbound, _, _, _, ⟨w, hadm, _⟩, hsolve⟩
  have hle : p.robots ≤ 2 := by
    change ∀ w, p.robots ≤ 2 at hbound
    exact hbound w
  exact small_impossible d p w hadm hle (hsolve w hadm trivial)

theorem worldClass_met (d : Multiplicity) : QuestionOn.Met (model d) worldClass := by
  let p := MobilityMatters.Variants.ObliviousExploration.CorrectedThree.program
  let w : ObliviousRingInstance := ⟨10, by decide⟩
  refine ⟨p, w, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ?_⟩
  exact SerialBatchAdapter.correctedThree_algorithmAsyncTask (by decide) (by decide) d

/-- Met requires one successful admitted instance, not a uniform all-ring algorithm. -/
theorem all_worlds_met (d : Multiplicity) : QuestionOn.Met (model d) (fun _ => True) := by
  obtain ⟨p, w, hadm, _, hsolve⟩ := worldClass_met d
  exact ⟨p, w, hadm, trivial, hsolve⟩

/-- The witness is an actual initialized allowed run, not an assumed safe run. -/
theorem corrected_run (d : Multiplicity) :
    ∃ pos : Fin 3 → ZMod 10, Function.Injective pos ∧
      ∃ e : AsyncExecution (obliviousRingSystem 10 3 d)
          (MobilityMatters.Variants.ObliviousExploration.CorrectedThree.program.toAlgorithm 10 d),
        e.c₀ = initialConfiguration (obliviousRingSystem 10 3 d)
          (MobilityMatters.Variants.ObliviousExploration.CorrectedThree.program.toAlgorithm 10 d) pos ∧
        SourceOperational.AllowedAsync e := by
  exact RingAsyncImpossibilities.initialized_class_nonempty (by decide) (by decide) _

/-- The constructed run satisfies the goal by the universal algorithm theorem;
no safety or success condition is assumed in its construction. -/
theorem corrected_run_goal (d : Multiplicity) :
    ∃ pos : Fin 3 → ZMod 10, Function.Injective pos ∧
      ∃ e : AsyncExecution (obliviousRingSystem 10 3 d)
          (MobilityMatters.Variants.ObliviousExploration.CorrectedThree.program.toAlgorithm 10 d),
        e.c₀ = initialConfiguration (obliviousRingSystem 10 3 d)
          (MobilityMatters.Variants.ObliviousExploration.CorrectedThree.program.toAlgorithm 10 d) pos ∧
        SourceOperational.AllowedAsync e ∧
        SourceOperational.Goal .exclusivePerpetual e.conf := by
  obtain ⟨pos, hp, e, hi, he⟩ := corrected_run d
  exact ⟨pos, hp, e, hi, he,
    SerialBatchAdapter.correctedThree_algorithmAsyncTask (by decide) (by decide) d pos hp e hi he⟩

theorem small_candidates (d : Multiplicity) :
    (∃ p w, p.robots = 1 ∧ (model d).admits p w ∧ worldClass w) ∧
    (∃ p w, p.robots = 2 ∧ (model d).admits p w ∧ worldClass w) := by
  exact ⟨⟨idle 1, ⟨10, by decide⟩, rfl, ⟨by decide, by decide⟩,
      ⟨by decide, by decide⟩⟩,
    ⟨idle 2, ⟨10, by decide⟩, rfl, ⟨by decide, by decide⟩,
      ⟨by decide, by decide⟩⟩⟩

/-- Both small teams have admitted candidate pairs in the all-world predicate. -/
theorem all_worlds_small_candidates (d : Multiplicity) :
    (∃ p w, p.robots = 1 ∧ (model d).admits p w ∧ True) ∧
    (∃ p w, p.robots = 2 ∧ (model d).admits p w ∧ True) := by
  obtain ⟨⟨p₁, w₁, h₁, a₁, _⟩, ⟨p₂, w₂, h₂, a₂, _⟩⟩ := small_candidates d
  exact ⟨⟨p₁, w₁, h₁, a₁, trivial⟩, ⟨p₂, w₂, h₂, a₂, trivial⟩⟩

/-- Scoped solvability and both small candidates, with a successful actual run. -/
theorem scoped_nonvacuity (d : Multiplicity) :
    QuestionOn.Met (model d) worldClass ∧
    (∃ p w, p.robots = 1 ∧ (model d).admits p w ∧ worldClass w) ∧
    (∃ p w, p.robots = 2 ∧ (model d).admits p w ∧ worldClass w) ∧
    ∃ pos : Fin 3 → ZMod 10, Function.Injective pos ∧
      ∃ e : AsyncExecution (obliviousRingSystem 10 3 d)
          (MobilityMatters.Variants.ObliviousExploration.CorrectedThree.program.toAlgorithm 10 d),
        e.c₀ = initialConfiguration (obliviousRingSystem 10 3 d)
          (MobilityMatters.Variants.ObliviousExploration.CorrectedThree.program.toAlgorithm 10 d) pos ∧
        SourceOperational.AllowedAsync e ∧
        SourceOperational.Goal .exclusivePerpetual e.conf := by
  exact ⟨worldClass_met d, (small_candidates d).1, (small_candidates d).2,
    corrected_run_goal d⟩

end MobilityMatters.Survey.ObliviousExploration.SerialAsyncScopedModel
