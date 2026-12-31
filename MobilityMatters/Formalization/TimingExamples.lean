module

public import MobilityMatters.Common.Measures

@[expose] public section

/-!
# Timing semantics regression examples

These examples distinguish eventual success in each admitted run from a
uniform natural-number deadline, and distinguish both from an empty run class.
They are semantic examples only, not survey-result discharges.
-/

namespace MobilityMatters.Formalization.TimingExamples

open MobilityMatters.Measures

def delayedGoal (delay t : ℕ) : Prop := delay ≤ t

def allRunsAdmitted (_delay : ℕ) : Prop := True

theorem each_delay_run_eventually_stays_successful :
    ∀ delay, ∃ t, ∀ s, t ≤ s → delayedGoal delay s := by
  intro delay
  refine ⟨delay, ?_⟩
  intro s hts
  exact hts

theorem no_uniform_delay_deadline :
    ∀ T, ¬ UniformTimeBound allRunsAdmitted delayedGoal T := by
  intro T hbound
  obtain ⟨t, ht, hgoal⟩ := hbound (T + 1) trivial
  dsimp [delayedGoal] at hgoal
  omega

theorem unbounded_worst_time_is_top :
    worstTime allRunsAdmitted delayedGoal = ⊤ :=
  worstTime_eq_top_iff.mpr no_uniform_delay_deadline

theorem empty_run_class_has_zero_worst_time :
    worstTime (fun _ : ℕ => False) delayedGoal = 0 := by
  apply worstTime_of_isEmpty
  intro delay h
  exact h

end MobilityMatters.Formalization.TimingExamples
