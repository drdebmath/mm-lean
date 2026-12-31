module

public import MobilityMatters.Matter.LCM

@[expose] public section

/-!
# Atomic activations as singleton round steps

The strong programmable-matter scheduler orders atomic particle activations fairly.
This file records the narrow bridge from a fair singleton round schedule to that
activation-based model.  It does not identify a round with a unit of physical time;
the interval `[t,t+1]` is a chosen embedding of round indices into the time line.
-/

namespace MobilityMatters.Matter

open MobilityMatters.Common
open MobilityMatters.Schedule

/-- The canonical activation run associated with a fair schedule that activates
exactly one particle in each round.  In round `t`, its unique active particle acts
during `[t,t+1]`. -/
noncomputable def atomicRun {ι : Type*} (σ : RoundSchedule ι)
    (hσ : IsSequential σ) : Run ι := sequentialRun σ hσ

/-- The canonical timed run satisfies the sequential scheduler. -/
theorem atomicRun_sequential {ι : Type*} {σ : RoundSchedule ι}
    (hσ : IsSequential σ) : SequentialScheduler (atomicRun σ hσ) :=
  sequentialRun_sequential hσ

/-- Hence the canonical timed run satisfies the strong scheduler: activations are
atomic and fair. -/
theorem atomicRun_strong {ι : Type*} {σ : RoundSchedule ι}
    (hσ : IsSequential σ) : StrongScheduler (atomicRun σ hσ) :=
  (atomicRun_sequential hσ).strong

/-- Every fair sequential activation run induces a singleton fair round schedule. -/
theorem scheduleOfRun_sequential {ι : Type*} {r : Run ι}
    (hr : SequentialScheduler r) : IsSequential (scheduleOfRun r) :=
  scheduleOfRun_isSequential hr

/-- Fairness of a particle event word is enough to make its singleton round
schedule fair; no ordering condition on the activation intervals is involved. -/
theorem scheduleOfRun_sequential_of_fair {ι : Type*} {r : Run ι}
    (hfair : r.Fair) : IsSequential (scheduleOfRun r) := by
  refine ⟨?_, ?_⟩
  · intro t
    exact ⟨(r t).particle, rfl⟩
  · intro p t
    obtain ⟨t', htt', hpt⟩ := hfair p t
    exact ⟨t', htt', by simp [scheduleOfRun, hpt]⟩

/-- Converting a fair sequential round schedule to its canonical activation run and
back recovers the original schedule.  This is equality of singleton particle events,
independent of any physical-time interpretation of the interval endpoints. -/
theorem scheduleOfRun_atomicRun {ι : Type*} {σ : RoundSchedule ι}
    (hσ : IsSequential σ) : scheduleOfRun (atomicRun σ hσ) = σ := by
  funext t
  change {sequentialActor σ hσ t} = σ t
  exact (Classical.choose_spec (hσ.1 t)).symm

/-- The event selected from the singleton schedule of an activation run is exactly
the particle named by that event. -/
theorem scheduleOfRun_actor {ι : Type*} (r : Run ι) (hfair : r.Fair) (t : ℕ) :
    sequentialActor (scheduleOfRun r)
      (scheduleOfRun_sequential_of_fair (r := r) hfair) t = (r t).particle := by
  let h := scheduleOfRun_sequential_of_fair (r := r) hfair
  let a := sequentialActor (scheduleOfRun r) h t
  have hspec : scheduleOfRun r t = ({a} : Set ι) :=
    Classical.choose_spec (h.1 t)
  have hmem : (r t).particle ∈ ({a} : Set ι) := by
    rw [← hspec]
    exact Set.mem_singleton (r t).particle
  exact (Set.mem_singleton_iff.mp hmem).symm

/-- On the singleton schedule `{a}`, the Common round engine changes the active
particle's position exactly by its Move function evaluated on the beginning-of-round
configuration (and the supplied orientation snapshot). -/
theorem singleton_step_position {ι : Type*} {S : Type*}
    (alg : Algorithm (amoebaSystem ι) S) (a : ι)
    (adv : ι → LocalOrientation) (c : Configuration (amoebaSystem ι) S) :
    (step (amoebaSystem ι) alg ({a} : Set ι) adv c a).1.1 =
      amoebaMove adv (fun i => (c i).1.1) a
        ((alg.compute (c a).2 ((amoebaSystem ι).look adv (fun i => (c i).1) a)).2.2) := by
  exact step_single_active alg adv c

/-- On the singleton schedule `{a}`, every other particle keeps its full
configuration. -/
theorem singleton_step_inactive {ι : Type*} {S : Type*}
    (alg : Algorithm (amoebaSystem ι) S) (a i : ι) (hi : i ≠ a)
    (adv : ι → LocalOrientation) (c : Configuration (amoebaSystem ι) S) :
    step (amoebaSystem ι) alg ({a} : Set ι) adv c i = c i := by
  exact step_inactive (amoebaSystem ι) alg {a} adv c (by simp [hi])

end MobilityMatters.Matter
