module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookCentralHalfInvDefs

@[expose] public section

/-!
# ASYNC uniform circle formation: shared *Move* helper of the Half-disk step files

Cleanup of task #6624: one proof of the lemma that `AsyncCircleLookCentralHalfInvStepClass2`
and `AsyncCircleLookCentralHalfInvStepClass5Mover` each proved. No survey row is touched.

| Source | Lean name | Status |
| --- | --- | --- |
| (helper) a *Move* keeps its target or ends | `c2s_phase_moving` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- One event keeps a moving robot moving towards the same target, or ends its *Move*. -/
theorem c2s_phase_moving {n : ℕ} {tg : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n tg)) (w : ℕ) (i : Fin n) (y : P)
    (h : (r.state w).phase i = .moving y) :
    (r.state (w + 1)).phase i = .idle ∨ (r.state (w + 1)).phase i = .moving y := by
  have hs : r.state (w + 1) = (r.state w).run (PlaneAlgo.algorithm axes_async (localAlgo n tg))
      (MobilityMatters.Assemble.PlaneEvents.planePaths axes_async (localAlgo n tg))
      (r.adv w) (r.ev w) := rfl
  rw [hs]
  generalize r.ev w = e
  cases e with
  | idle => exact Or.inr h
  | look j =>
    by_cases hij : i = j
    · subst hij
      simp [MobilityMatters.Assemble.PlaneEvents.EState.run, h]
    · simp only [MobilityMatters.Assemble.PlaneEvents.EState.run]
      split <;> simp [Function.update_of_ne hij, h]
  | compute j =>
    by_cases hij : i = j
    · subst hij
      simp [MobilityMatters.Assemble.PlaneEvents.EState.run, h]
    · simp only [MobilityMatters.Assemble.PlaneEvents.EState.run]
      split <;> simp [Function.update_of_ne hij, h]
  | progress j q =>
    simp only [MobilityMatters.Assemble.PlaneEvents.EState.run]
    split
    · split <;> exact Or.inr h
    · exact Or.inr h
  | arrive j =>
    by_cases hij : i = j
    · subst hij
      simp [MobilityMatters.Assemble.PlaneEvents.EState.run, h]
    · simp only [MobilityMatters.Assemble.PlaneEvents.EState.run]
      split <;> simp [Function.update_of_ne hij, h]

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
