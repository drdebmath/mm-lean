module

public import MobilityMatters.Survey.ObliviousExploration.RingBatchWitness
public import MobilityMatters.Survey.ObliviousExploration.RingBatchFairness

@[expose] public section

/-! Repetition of an arbitrary round schedule into three simultaneous batches.
The positional stuttering and boundary equalities transfer the exclusive
perpetual goal to actual round executions, and hence give a task implication. -/

namespace MobilityMatters.Survey.ObliviousExploration.RingAsyncBatches

open Classical MobilityMatters.Common MobilityMatters.Schedule
open MobilityMatters.Assemble.GraphRobots

/-- Every round's selected set is used for all three LCM batches. -/
def repeatRounds {k : ℕ} (σ : RoundSchedule (Fin k)) : RoundSchedule (Fin k) :=
  fun t => σ (t / 3)

/-- Arbitrary round-local frames, used at Look (and harmlessly repeated). -/
def repeatFrames {k : ℕ} (f : ℕ → Fin k → Bool) : ℕ → Fin k → Bool :=
  fun t => f (t / 3)

theorem repeatRounds_fair {k : ℕ} (σ : RoundSchedule (Fin k))
    (hf : σ.Fair) : (repeatRounds σ).Fair := by
  intro i T
  obtain ⟨t, ht, hi⟩ := hf i T
  refine ⟨3 * t, by omega, ?_⟩
  simpa [repeatRounds] using hi

/-- The expanded trace is fair for every fair round schedule, not merely the
all-active schedule. Fairness counts completed Move phases. -/
theorem repeated_batch_fair {n k : ℕ} {d : Multiplicity} {S : Type*}
    (alg : Algorithm (obliviousRingSystem n k d) S)
    (cfg : Configuration (obliviousRingSystem n k d) S)
    (σ : RoundSchedule (Fin k)) (frames : ℕ → Fin k → Bool)
    (hf : σ.Fair) : Fair alg cfg (repeatRounds σ) (repeatFrames frames) :=
  fair_of_active alg cfg _ _ (repeatRounds_fair σ hf)

/-- Three identical selections reset all local phases, even for robots not
selected and without any assumptions on caches. -/
theorem three_repeated_phases {n k : ℕ} {d : Multiplicity} {S : Type*}
    (alg : Algorithm (obliviousRingSystem n k d) S)
    (a : Set (Fin k)) (f g h : Fin k → Bool) (s : State n k d S)
    (hp : ∀ i, s.phase i = .look) :
    ∀ i, (step alg a h (step alg a g (step alg a f s))).phase i = .look := by
  intro i
  by_cases hi : i ∈ a <;> simp [step, hi, hp, Phase.next]

/-- At every round boundary all robots are ready for a new Look. -/
theorem repeated_boundary_phase {n k : ℕ} {d : Multiplicity} {S : Type*}
    (alg : Algorithm (obliviousRingSystem n k d) S)
    (cfg : Configuration (obliviousRingSystem n k d) S)
    (σ : RoundSchedule (Fin k)) (frames : ℕ → Fin k → Bool) (t : ℕ) :
    ∀ i, (trace alg cfg (repeatRounds σ) (repeatFrames frames) (3*t)).phase i = .look := by
  induction t with
  | zero => simp [trace, ready]
  | succ t ih =>
    have heq : 3 * (t + 1) = 3*t+2+1 := by omega
    rw [heq]
    simp only [trace, repeatRounds, repeatFrames]
    simp only [show (3*t)/3=t by omega, show (3*t+1)/3=t by omega,
      show (3*t+2)/3=t by omega]
    exact three_repeated_phases alg (σ t) (frames t) (frames t) (frames t) _ ih

/-- Boundary configurations follow the genuine atomic round recurrence. -/
theorem repeated_boundary_step {n k : ℕ} {d : Multiplicity} {S : Type*}
    (alg : Algorithm (obliviousRingSystem n k d) S)
    (cfg : Configuration (obliviousRingSystem n k d) S)
    (σ : RoundSchedule (Fin k)) (frames : ℕ → Fin k → Bool) (t : ℕ) :
    (trace alg cfg (repeatRounds σ) (repeatFrames frames) (3*(t+1))).core.conf =
      MobilityMatters.Common.step (obliviousRingSystem n k d) alg (σ t) (frames t)
        (trace alg cfg (repeatRounds σ) (repeatFrames frames) (3*t)).core.conf := by
  have heq : 3 * (t + 1) = 3*t+2+1 := by omega
  rw [heq]
  simp only [trace, repeatRounds, repeatFrames]
  simp only [show (3*t)/3=t by omega, show (3*t+1)/3=t by omega,
    show (3*t+2)/3=t by omega]
  exact three_batches_eq_round_of_look_phase alg (σ t) (frames t) (frames t) (frames t)
    _ (repeated_boundary_phase alg cfg σ frames t)

/-- The constructed batch trace preserves every configuration of an arbitrary
round execution, including its initial configuration and adversarial frames. -/
theorem repeated_boundary_eq_execution {n k : ℕ} {d : Multiplicity} {S : Type*}
    {alg : Algorithm (obliviousRingSystem n k d) S}
    (e : Execution (obliviousRingSystem n k d) alg) (t : ℕ) :
    (trace alg (e.conf 0) (repeatRounds e.sched) (repeatFrames e.adv) (3*t)).core.conf =
      e.conf t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have h := repeated_boundary_step alg (e.conf 0) e.sched (fun t => e.adv t) t
    rw [ih, ← e.step_eq t] at h
    exact h

/-- Look and Compute batches do not change any robot's node; Compute may
change private memory, so equality of full configurations is not asserted. -/
theorem repeated_stutter {n k : ℕ} {d : Multiplicity} {S : Type*}
    (alg : Algorithm (obliviousRingSystem n k d) S)
    (cfg : Configuration (obliviousRingSystem n k d) S)
    (σ : RoundSchedule (Fin k)) (frames : ℕ → Fin k → Bool) (t : ℕ) (i : Fin k) :
    ((trace alg cfg (repeatRounds σ) (repeatFrames frames) (3*t+1)).core.conf i).1.1 =
      ((trace alg cfg (repeatRounds σ) (repeatFrames frames) (3*t)).core.conf i).1.1 ∧
    ((trace alg cfg (repeatRounds σ) (repeatFrames frames) (3*t+2)).core.conf i).1.1 =
      ((trace alg cfg (repeatRounds σ) (repeatFrames frames) (3*t)).core.conf i).1.1 := by
  let s := trace alg cfg (repeatRounds σ) (repeatFrames frames) (3*t)
  have hp : ∀ i, s.phase i = .look := repeated_boundary_phase alg cfg σ frames t
  have h1 : ((step alg (σ t) (frames t) s).core.conf i).1.1 = (s.core.conf i).1.1 := by
    by_cases hi : i ∈ σ t <;>
      simp [step, actorUpdate, hi, hp, Phase.event, Async.AState.run, Function.update]
  have h2 : ((step alg (σ t) (frames t) (step alg (σ t) (frames t) s)).core.conf i).1.1 =
      ((step alg (σ t) (frames t) s).core.conf i).1.1 := by
    by_cases hi : i ∈ σ t <;>
      simp [step, actorUpdate, hi, hp, Phase.next, Phase.event, Async.AState.run,
        Function.update]
  constructor
  · simpa [trace, repeatRounds, repeatFrames, s, show (3*t)/3=t by omega] using h1
  · simpa [trace, repeatRounds, repeatFrames, s, show (3*t)/3=t by omega,
      show (3*t+1)/3=t by omega] using h2.trans h1

/-- Every batch position equals its enclosing round boundary position. -/
theorem repeated_conf_eq_execution {n k : ℕ} {d : Multiplicity} {S : Type*}
    {alg : Algorithm (obliviousRingSystem n k d) S}
    (e : Execution (obliviousRingSystem n k d) alg) (u : ℕ) (i : Fin k) :
    ((trace alg (e.conf 0) (repeatRounds e.sched) (repeatFrames e.adv) u).core.conf i).1.1 =
      (e.conf (u / 3) i).1.1 := by
  have hr : u % 3 < 3 := Nat.mod_lt u (by decide)
  have hs := repeated_stutter alg (e.conf 0) e.sched e.adv (u / 3) i
  have hb := congrArg (fun c => (c i).1.1) (repeated_boundary_eq_execution e (u / 3))
  rcases (show u % 3 = 0 ∨ u % 3 = 1 ∨ u % 3 = 2 by omega) with h | h | h
  · have hu : u = 3*(u/3) := by omega
    conv_lhs => rw [hu]
    exact hb
  · have hu : u = 3*(u/3)+1 := by omega
    conv_lhs => rw [hu]
    exact hs.1.trans hb
  · have hu : u = 3*(u/3)+2 := by omega
    conv_lhs => rw [hu]
    exact hs.2.trans hb

/-- Coverage and both safety clauses transfer without assuming the round goal. -/
theorem repeated_goal_implies_round_goal {n k : ℕ} {d : Multiplicity} {S : Type*}
    {alg : Algorithm (obliviousRingSystem n k d) S}
    (e : Execution (obliviousRingSystem n k d) alg)
    (h : SourceOperational.Goal .exclusivePerpetual
      (fun t => (trace alg (e.conf 0) (repeatRounds e.sched) (repeatFrames e.adv) t).core.conf)) :
    SourceOperational.RoundGoal .exclusivePerpetual e := by
  refine ⟨?_, ?_, ?_⟩
  · intro i v T
    obtain ⟨u, hu, hv⟩ := h.1 i v (3*T)
    refine ⟨u/3, by omega, ?_⟩
    simpa [onNode, nodeOf, repeated_conf_eq_execution e u i] using hv
  · intro t
    simpa [repeated_boundary_eq_execution e t] using h.2.1 (3*t)
  · intro t i j hij hex
    apply h.2.2 (3*t+2) i j hij
    have hsi := (repeated_stutter alg (e.conf 0) e.sched e.adv t i).2
    have hsj := (repeated_stutter alg (e.conf 0) e.sched e.adv t j).2
    have hb := repeated_boundary_eq_execution e t
    have hn := repeated_boundary_eq_execution e (t+1)
    have ht : 3*t+2+1 = 3*(t+1) := by omega
    simpa [ht, hsi, hsj, hb, hn] using hex

/-- A correct batch task implies the fair SSYNC source round task. -/
theorem task_implies_fair_ssync {n k : ℕ} {d : Multiplicity} {S : Type*}
    {alg : Algorithm (obliviousRingSystem n k d) S}
    (h : Task .exclusivePerpetual alg) :
    SourceOperational.AlgorithmRoundTask IsSSync .exclusivePerpetual alg := by
  intro pos hp e hi hs
  apply repeated_goal_implies_round_goal e
  have hf := repeated_batch_fair alg (e.conf 0) e.sched e.adv hs.2
  have ht := h pos hp (repeatRounds e.sched) (repeatFrames e.adv) (by simpa [hi] using hf)
  simpa [hi] using ht

end MobilityMatters.Survey.ObliviousExploration.RingAsyncBatches
