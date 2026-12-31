module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookCentralHalfGeometry

@[expose] public section

/-!
# ASYNC uniform circle formation: one event seen from one robot (shared engine helper)

Flocchini2017Uniform arXiv, Lemmas 5.3.4-5.3.6, pp. 59-63. Shared by the Half-disk step engine
(`centralHalf_step_engine`), the Co-radial exit (`hxo_engine_robot`) and the single-ray invariant
(`hfs_engine_robot`), which were three identical copies (task #6558).

| Source | Lean name | Status |
| --- | --- | --- |
| engine: one event, one robot | `centralHalf_engine_robot` | PROVED (helper) |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- One event of the engine, seen from one robot `i`: either `i` keeps its position, or the event
is a *progress* or *arrive* event of `i`, `i` was moving towards some `y`, and its new position
lies on the segment from its old position to `y` (`EState.run`, PlaneEventModel.lean). -/
theorem centralHalf_engine_robot {n : ℕ} {tg : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n tg)) (w : ℕ) (i : Fin n) :
    r.posAt (w + 1) i = r.posAt w i ∨
      ∃ y : P, (r.state w).phase i = .moving y ∧
        r.posAt (w + 1) i ∈ segment ℝ (r.posAt w i) y ∧
        ((∃ q, r.ev w = .progress i q) ∨ r.ev w = .arrive i) := by
  have hs : r.state (w + 1) = (r.state w).run (PlaneAlgo.algorithm axes_async (localAlgo n tg))
      (MobilityMatters.Assemble.PlaneEvents.planePaths axes_async (localAlgo n tg))
      (r.adv w) (r.ev w) := rfl
  unfold PlaneEventRun.posAt MobilityMatters.Assemble.PlaneEvents.ERun.pos
  rw [hs]
  generalize he : r.ev w = e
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
          refine Or.inr ⟨y, hj, ?_, Or.inl ⟨q, rfl⟩⟩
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
        refine Or.inr ⟨y, hj, ?_, Or.inr rfl⟩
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

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
