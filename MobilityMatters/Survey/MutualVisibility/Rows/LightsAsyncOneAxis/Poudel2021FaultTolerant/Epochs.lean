module

public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.Program
public import MobilityMatters.Assemble.Plane.EventCycles

@[expose] public section

/-!
# Mutual visibility, Lights ASYNC one axis: epochs exist in every admitted event run

Stub of hub task #1722 (split).  Status: `epochs_exist` PROVED (hub task #1726).

Engine fact (no algorithm): fairness of the correct non-terminated robots gives `m` consecutive
epochs (`PlaneEventRun.EpochsOn`) from time `0`; terminated robots are excused once halted.

Proof: a correct robot that terminates at time `t` meets every epoch ending after `t`; a correct
robot that never terminates completes infinitely many cycles (`eventAdmitted`), and between two
completions it looks (`ERun.exists_looks_of_idle`, `ERun.phase_idle_of_completes`), so it has a full cycle after
every time (`ERun.cycle_of_completes`).  One epoch from `s` ends after the latest of these finitely many times
(`ep_epoch`); induction gives `m` of them.  The event helpers are the shared lemmas of
`Assemble/Plane/EventCycles.lean` (hub task #6489).  Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.Epochs

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.Program

/-- An admitted run has an epoch of its correct robots from every time. -/
theorem ep_epoch {k : ℕ} {alg : PlaneAlgo axes_lights_async_one_axis k}
    (r : PlaneEventRun axes_lights_async_one_axis alg) (d : PlaneEventCrash r)
    (hfair : ∀ i, i ∉ d.crashed → ¬ r.Halts i → ∀ T, ∃ t ≥ T, r.Completes t i) (s : ℕ) :
    ∃ u, r.EpochOn d.crashedᶜ s u := by
  classical
  have hN : ∀ i, ∃ N : ℕ, i ∈ d.crashedᶜ → (∃ t < N, r.HaltsAt t i) ∨
      ∃ a b, s ≤ a ∧ a ≤ b ∧ b < N ∧ r.Looks a i ∧ r.Completes b i := by
    intro i
    by_cases hi : i ∈ d.crashedᶜ
    · by_cases hh : r.Halts i
      · obtain ⟨t, ht⟩ := hh
        exact ⟨t + 1, fun _ => Or.inl ⟨t, by omega, ht⟩⟩
      · obtain ⟨a, b, hsa, hab, ha, hb⟩ := Assemble.PlaneEvents.ERun.cycle_of_completes r (hfair i hi hh) s
        exact ⟨b + 1, fun _ => Or.inr ⟨a, b, hsa, hab, by omega, ha, hb⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose N hN using hN
  refine ⟨s + Finset.univ.sup N, Nat.le_add_right _ _, fun i hi => ?_⟩
  have hle : N i ≤ Finset.univ.sup N := Finset.le_sup (Finset.mem_univ i)
  rcases hN i hi with ⟨t, ht, h⟩ | ⟨a, b, h1, h2, h3, h4, h5⟩
  · exact Or.inl ⟨t, by omega, h⟩
  · exact Or.inr ⟨a, b, h1, h2, by omega, h4, h5⟩

/-- **Epochs exist**: every admitted event run of the variant has `m` consecutive epochs of
its correct robots from time `0`. -/
theorem epochs_exist : EpochsStmt := by
  intro k alg c₀ r d hadm m
  obtain ⟨-, -, -, hfair, -⟩ := hadm
  have key : ∀ m s, ∃ T, r.EpochsOn d.crashedᶜ m s T := by
    intro m
    induction m with
    | zero => exact fun s => ⟨s, le_rfl⟩
    | succ m ih =>
      intro s
      obtain ⟨u, hu⟩ := ep_epoch r d hfair s
      obtain ⟨T, hT⟩ := ih u
      exact ⟨T, u, hu, hT⟩
  exact key m 0

end MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.Epochs
