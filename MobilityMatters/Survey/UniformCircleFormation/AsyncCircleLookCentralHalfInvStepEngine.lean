module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookCentralHalfInvDefs
public import MobilityMatters.Survey.UniformCircleFormation.Shared.CentralhalfEngineRobot

@[expose] public section

/-!
# ASYNC uniform circle formation: Half-disk prefix invariant, step (engine: one event)

Flocchini2017Uniform arXiv, procedure Half-disk p. 36 and Lemmas 5.3.4–5.3.6, pp. 59–63.
Piece of task #2417 (`centralHalf_inv_step_core`, the step of the Half-disk prefix invariant
`CentralHalfInvCore`, AsyncCircleLookCentralHalfInvDefs.lean).

| Source | Lean name | Status |
| --- | --- | --- |
| Lemmas 5.3.4–5.3.6, Half-disk step | `centralHalf_step_engine` | PROVED |
| (helper) one robot under one event | `centralHalf_engine_robot` | PROVED (now in Shared/CentralhalfEngineRobot.lean) |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- One event of the engine: at most one robot changes position, a Look moves nobody, and a robot
that changes position was moving towards some `y` and stays on the segment to `y`. -/
theorem centralHalf_step_engine {n : ℕ} {tg : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n tg)) (s : ℕ) :
    (∀ i j, i ≠ j → r.posAt (s + 1) i ≠ r.posAt s i → r.posAt (s + 1) j = r.posAt s j) ∧
    (∀ k i, r.ev s = .look k → r.posAt (s + 1) i = r.posAt s i) ∧
    (∀ i, r.posAt (s + 1) i ≠ r.posAt s i → ∃ y : P, (r.state s).phase i = .moving y ∧
      r.posAt (s + 1) i ∈ segment ℝ (r.posAt s i) y) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij hi
    rcases centralHalf_engine_robot r s j with hj | ⟨_, _, _, hej⟩
    · exact hj
    rcases centralHalf_engine_robot r s i with h | ⟨_, _, _, hei⟩
    · exact absurd h hi
    exfalso
    apply hij
    rcases hei with ⟨q, hq⟩ | hq <;> rcases hej with ⟨q', hq'⟩ | hq' <;> rw [hq] at hq' <;>
      cases hq' <;> rfl
  · intro k i hk
    rcases centralHalf_engine_robot r s i with h | ⟨_, _, _, he⟩
    · exact h
    rcases he with ⟨q, hq⟩ | hq <;> rw [hk] at hq <;> cases hq
  · intro i hi
    rcases centralHalf_engine_robot r s i with h | ⟨y, hy, hm, -⟩
    · exact absurd h hi
    · exact ⟨y, hy, hm⟩

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
