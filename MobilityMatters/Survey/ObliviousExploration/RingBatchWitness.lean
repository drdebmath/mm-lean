module

public import MobilityMatters.Survey.ObliviousExploration.RingAsyncBatches

@[expose] public section

/-!
# Initialized fair simultaneous-phase executions exist

The batch engine is total, and its fair class is nonempty for every program
and initial placement. The all-active schedule performs Look, Compute and Move
cyclically, even when the computed action is stay. Fairness is in completed
cycles, not in physical displacement. No success hypothesis is used.
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingAsyncBatches

open Classical MobilityMatters.Common MobilityMatters.Schedule
open MobilityMatters.Assemble.GraphRobots

def clockPhase (t : ℕ) : Phase :=
  if t % 3 = 0 then .look else if t % 3 = 1 then .compute else .move

theorem clockPhase_next (t : ℕ) : clockPhase (t + 1) = (clockPhase t).next := by
  have ht : t % 3 < 3 := Nat.mod_lt t (by decide)
  have hc : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
  rcases hc with hc | hc | hc <;>
    simp [clockPhase, Nat.add_mod, hc, Phase.next]

theorem all_active_phase {n k : ℕ} {d : Multiplicity} {S : Type*}
    (alg : Algorithm (obliviousRingSystem n k d) S)
    (cfg : Configuration (obliviousRingSystem n k d) S)
    (frames : ℕ → Fin k → Bool) (t : ℕ) (i : Fin k) :
    (trace alg cfg (fun _ => Set.univ) frames t).phase i = clockPhase t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change (step alg Set.univ (frames t)
      (trace alg cfg (fun _ => Set.univ) frames t)).phase i = clockPhase (t + 1)
    rw [phase_step]
    simp only [Set.mem_univ, ite_true, ih, clockPhase_next]

/-- Every program and placement has a genuine fair batch execution, for
arbitrary per-event frame choices. -/
theorem all_active_fair {n k : ℕ} {d : Multiplicity} {S : Type*}
    (alg : Algorithm (obliviousRingSystem n k d) S)
    (cfg : Configuration (obliviousRingSystem n k d) S)
    (frames : ℕ → Fin k → Bool) :
    Fair alg cfg (fun _ => Set.univ) frames := by
  intro i T
  refine ⟨3 * T + 2, by omega, Set.mem_univ i, ?_⟩
  rw [all_active_phase]
  simp [clockPhase, Nat.add_mod]

theorem trace_initial {n k : ℕ} {d : Multiplicity} {S : Type*}
    (alg : Algorithm (obliviousRingSystem n k d) S)
    (cfg : Configuration (obliviousRingSystem n k d) S)
    (active : RoundSchedule (Fin k)) (frames : ℕ → Fin k → Bool) :
    (trace alg cfg active frames 0).core.conf = cfg := rfl

/-- The simultaneous round adapter does not require empty old caches. Every
active robot overwrites its own snapshot in Look before computing its move. -/
theorem three_batches_eq_round_of_look_phase {n k : ℕ} {d : Multiplicity} {S : Type*}
    (alg : Algorithm (obliviousRingSystem n k d) S)
    (active : Set (Fin k)) (lookFrames computeFrames moveFrames : Fin k → Bool)
    (s : State n k d S) (hp : ∀ i, s.phase i = .look) :
    (step alg active moveFrames
      (step alg active computeFrames (step alg active lookFrames s))).core.conf =
        MobilityMatters.Common.step (obliviousRingSystem n k d) alg active lookFrames s.core.conf := by
  funext i
  by_cases hi : i ∈ active
  · simp [step, actorUpdate, hp, Phase.next, Phase.event, Async.AState.run,
      MobilityMatters.Common.step, hi, Function.update, obliviousRingSystem]
  · simp [step, MobilityMatters.Common.step, hi]

/-- No initialization or fairness vacuity is hidden in the new task class. -/
theorem initialized_fair_trace_exists {n k : ℕ} {d : Multiplicity} {S : Type*}
    (alg : Algorithm (obliviousRingSystem n k d) S) (pos : Fin k → ZMod n) :
    ∃ active : RoundSchedule (Fin k), ∃ frames : ℕ → Fin k → Bool,
      (trace alg (initialConfiguration (obliviousRingSystem n k d) alg pos)
        active frames 0).core.conf =
          initialConfiguration (obliviousRingSystem n k d) alg pos ∧
      Fair alg (initialConfiguration (obliviousRingSystem n k d) alg pos) active frames :=
  ⟨fun _ => Set.univ, fun _ _ => true, rfl, all_active_fair alg _ _⟩

end MobilityMatters.Survey.ObliviousExploration.RingAsyncBatches
