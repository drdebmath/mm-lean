module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases

@[expose] public section

/-!
# Shared fact: one event moves a robot only along its current movement

Previously proved separately as `fls_event` (AsyncCircleFinishStep) and `chx_event`
(AsyncCircleLookCentralHalfInvExit); cleanup task #6603.

| Source | Lean name | Status |
| --- | --- | --- |
| event engine (elementary) | `dup_fls_event` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

/-- A robot that changes its position was moving to some `y`; it advances on `[pos, y]` and then
keeps moving to `y` or becomes idle. -/
theorem dup_fls_event {n : ℕ} {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg))
    (w : ℕ) (i : Fin n) :
    r.posAt (w + 1) i = r.posAt w i ∨ ∃ y : P, (r.state w).phase i = .moving y ∧
      ((r.state (w + 1)).phase i = .idle ∨ (r.state (w + 1)).phase i = .moving y) ∧
      r.posAt (w + 1) i ∈ segment ℝ (r.posAt w i) y := by
  have hs : r.state (w + 1) = (r.state w).run (PlaneAlgo.algorithm axes_async (localAlgo n tg))
      (MobilityMatters.Assemble.PlaneEvents.planePaths axes_async (localAlgo n tg))
      (r.adv w) (r.ev w) := rfl
  unfold PlaneEventRun.posAt MobilityMatters.Assemble.PlaneEvents.ERun.pos
  rw [hs]
  generalize r.ev w = e
  cases e with
  | idle => exact Or.inl rfl
  | look j =>
    simp only [MobilityMatters.Assemble.PlaneEvents.EState.run]
    split
    · exact Or.inl rfl
    · exact Or.inl rfl
  | compute j =>
    simp only [MobilityMatters.Assemble.PlaneEvents.EState.run]
    split
    · left
      delta Function.update
      dsimp only
      split
      · rename_i h
        subst h
        rfl
      · rfl
    · exact Or.inl rfl
  | progress j q =>
    simp only [MobilityMatters.Assemble.PlaneEvents.EState.run]
    split
    · rename_i y hj
      split
      · rename_i hon
        by_cases hij : i = j
        · subst hij
          refine Or.inr ⟨y, hj, Or.inr hj, ?_⟩
          delta Function.update
          dsimp only
          split
          · exact hon
          · rename_i h
            exact absurd rfl h
        · left
          delta Function.update
          dsimp only
          split
          · rename_i h
            exact absurd h hij
          · rfl
      · exact Or.inl rfl
    · exact Or.inl rfl
  | arrive j =>
    simp only [MobilityMatters.Assemble.PlaneEvents.EState.run]
    split
    · rename_i y hj
      by_cases hij : i = j
      · subst hij
        refine Or.inr ⟨y, hj, Or.inl (Function.update_self _ _ _), ?_⟩
        delta Function.update
        dsimp only
        split
        · exact right_mem_segment ℝ _ _
        · rename_i h
          exact absurd rfl h
      · left
        delta Function.update
        dsimp only
        split
        · rename_i h
          exact absurd h hij
        · rfl
    · exact Or.inl rfl

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
