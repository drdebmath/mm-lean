module

public import MobilityMatters.Survey.MutualVisibility.Models.LightsAsyncOneAxis
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.Assemble
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.Epochs
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.Safety
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.Progress
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgramNC
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.SafetyNC

@[expose] public section

/-!
# Mutual visibility, Lights ASYNC non-rigid one axis: a three-colour O(N)-epoch solver ([Poudel2021FaultTolerant], f = 0)

Stub of hub task #1705 (split), worked in hub task #1722.  Status: PROVED (28 Nov 2026: the
pieces `SafetyNC.safety` and `Progress.progress` (#1728, over `ProgramNC`), and
`GeometryNC`, `BridgeNC` they use, are proved).

The algorithmic core of [Poudel2021FaultTolerant] Theorem 1.1 p. 118 and Lemma 5.7 p. 132
(f = 0: at most 2N + 1 epochs) in the uniform model `model_lights_async_one_axis`: one team-free
program (`model_lights_async_one_axis.Algo`) and one constant `C` such that, on every admitted
instance with at least three robots (every n >= 3, injective start, every admitted ASYNC non-rigid
event run, every one-axis frame choice), the program uses at most three colours, meets the goal
(no collision at any event time, eventually every pair mutually visible and every robot still),
its epoch count is bounded (`timeBounded`) and at most `C * size + C` (`size = team` on admitted
worlds).  The row `obligation_Poudel2021FaultTolerant_lights_async_one_axis_2_at_model` follows
from it (task #1705).

The program is `ProgramNC.poudelAlgoNC`: Algorithm 3 with the destination capped by the North-cone
conditions of Algorithm 4 (coordinator ruling of 27 Nov 2026).  The first program
`Program.poudelAlgo` (no North-cone cap) does not meet the goal: `Counter1766.progress_false`
(`Lean/ownscratch/lane2/Refute1728.lean`).  The imports of `Safety` and `Assemble` stay because the
stub fixes them; this file uses `Epochs.epochs_exist` (generic over programs) and
`Assemble.as_leastBound_le` from the old pieces.

| source | Lean name | status |
|---|---|---|
| [Poudel2021FaultTolerant] Thm 1.1 p. 118, Lemma 5.7 p. 132 (f = 0), the solver with `C = 10` | `three_colour_solver_exists` | PROVED (through `SafetyNC.safety`, `Progress.progress`) |
| the model-level statement from the per-run statements of `poudelProgNC` (copy of `Assemble.assemble`, #1729) | `assembleNC` | PROVED |
| Algorithm 3 (pp. 127-130) with the Algorithm 4 North-cone cap, destination as an explicit point | `ProgramNC.poudelProgNC`, `ProgramNC.poudelAlgoNC` | DEFINED |
-/

namespace MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.Solver

open MobilityMatters.Formalization
open MobilityMatters.Survey.MutualVisibility.Models

open MobilityMatters.Assemble.Plane MobilityMatters.Common MobilityMatters.Plane in
/-- **The model-level statement** for `ProgramNC.poudelAlgoNC` from its per-run statements, with
`C = 10` (copy of `Assemble.assemble`, hub task #1729, for the program with the North-cone cap). -/
theorem assembleNC (hE : Program.EpochsStmt) (hS : ProgramNC.SafetyStmtNC)
    (hP : ProgramNC.ProgressStmtNC) :
    ∀ w : model_lights_async_one_axis.World,
      model_lights_async_one_axis.admits ProgramNC.poudelAlgoNC w →
        3 ≤ model_lights_async_one_axis.team w →
        model_lights_async_one_axis.coloursAt ProgramNC.poudelAlgoNC w ≤ 3 ∧
        model_lights_async_one_axis.Solves ProgramNC.poudelAlgoNC w ∧
        model_lights_async_one_axis.timeBounded ProgramNC.poudelAlgoNC w ∧
        model_lights_async_one_axis.time ProgramNC.poudelAlgoNC w ≤
          10 * model_lights_async_one_axis.size w + 10 := by
  rintro ⟨⟨k, inst⟩, hwf⟩ - hk
  have hk3 : 3 ≤ k := hk
  have hT : TeamOk goal_lights_async_one_axis.team k := hwf.1
  have hinj : Function.Injective inst.start := hwf.2.2
  have hev : (parts_lights_async_one_axis.readings axes_lights_async_one_axis
      goal_lights_async_one_axis).events := ⟨rfl, rfl⟩
  have hrun : Compose.uniformRun axes_lights_async_one_axis goal_lights_async_one_axis
      (parts_lights_async_one_axis.readings axes_lights_async_one_axis goal_lights_async_one_axis)
      (parts_lights_async_one_axis.admitsIdle axes_lights_async_one_axis
        goal_lights_async_one_axis rfl) ProgramNC.poudelAlgoNC () k =
      ⟨k, ProgramNC.poudelProgNC.run k, ProgramNC.poudelAlgoNC.2 k hT⟩ := by
    unfold Compose.uniformRun
    exact dite_eq_left hT
  have htb : (parts_lights_async_one_axis.events axes_lights_async_one_axis).timeBound k
      (ProgramNC.poudelProgNC.run k) ⟨k, inst⟩ (10 * k + 10) := by
    intro h r d hadm T hTe
    obtain ⟨hst, hsee⟩ := hP k inst hk3 hinj r d hadm T hTe
    show (∀ t, NoCollisionOn Finset.univ (r.posAt t)) ∧
      (∀ i ∈ Finset.univ, Survey.MutualVisibility.StoppedFrom r.posAt i T) ∧
        ∀ t ≥ T, SeeEachOtherOn Finset.univ (r.posAt t)
    exact ⟨hS k inst hk3 hinj r d hadm, fun i _ => hst i, hsee⟩
  have hsz : (Finset.univ.image inst.start).card = k := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (parts_lights_async_one_axis.readings axes_lights_async_one_axis
        goal_lights_async_one_axis).colours
      (Compose.uniformRun axes_lights_async_one_axis goal_lights_async_one_axis
        (parts_lights_async_one_axis.readings axes_lights_async_one_axis goal_lights_async_one_axis)
        (parts_lights_async_one_axis.admitsIdle axes_lights_async_one_axis
          goal_lights_async_one_axis rfl) ProgramNC.poudelAlgoNC () k).2.1.c ≤ 3
    rw [hrun]
    show ProgramNC.poudelProgNC.c ≤ 3
    exact le_of_eq ProgramNC.poudelProgNC_c
  · show (Compose.modelOf axes_lights_async_one_axis goal_lights_async_one_axis
        (parts_lights_async_one_axis.readings axes_lights_async_one_axis
          goal_lights_async_one_axis)).Solves
      (Compose.uniformRun axes_lights_async_one_axis goal_lights_async_one_axis
        (parts_lights_async_one_axis.readings axes_lights_async_one_axis goal_lights_async_one_axis)
        (parts_lights_async_one_axis.admitsIdle axes_lights_async_one_axis
          goal_lights_async_one_axis rfl) ProgramNC.poudelAlgoNC () k) ⟨⟨k, inst⟩, hwf⟩
    rw [hrun]
    refine ⟨rfl, ?_⟩
    rw [ite_eq_left hev]
    intro h r d hadm
    obtain ⟨T, hTe⟩ := hE k _ _ r d hadm (10 * k + 10)
    obtain ⟨hst, hsee⟩ := hP k inst hk3 hinj r d hadm T hTe
    show mutualVisibilityHolds .terminating r.posAt
    exact mutualVisibilityHolds_iff.2 ⟨T, hS k inst hk3 hinj r d hadm, fun i _ => hst i, hsee⟩
  · show (Compose.modelOf axes_lights_async_one_axis goal_lights_async_one_axis
        (parts_lights_async_one_axis.readings axes_lights_async_one_axis
          goal_lights_async_one_axis)).timeBounded
      (Compose.uniformRun axes_lights_async_one_axis goal_lights_async_one_axis
        (parts_lights_async_one_axis.readings axes_lights_async_one_axis goal_lights_async_one_axis)
        (parts_lights_async_one_axis.admitsIdle axes_lights_async_one_axis
          goal_lights_async_one_axis rfl) ProgramNC.poudelAlgoNC () k) ⟨⟨k, inst⟩, hwf⟩
    rw [hrun]
    dsimp only [Compose.modelOf]
    rw [ite_eq_left hev]
    exact ⟨10 * k + 10, htb⟩
  · show (Compose.modelOf axes_lights_async_one_axis goal_lights_async_one_axis
        (parts_lights_async_one_axis.readings axes_lights_async_one_axis
          goal_lights_async_one_axis)).time
      (Compose.uniformRun axes_lights_async_one_axis goal_lights_async_one_axis
        (parts_lights_async_one_axis.readings axes_lights_async_one_axis goal_lights_async_one_axis)
        (parts_lights_async_one_axis.admitsIdle axes_lights_async_one_axis
          goal_lights_async_one_axis rfl) ProgramNC.poudelAlgoNC () k) ⟨⟨k, inst⟩, hwf⟩ ≤
        10 * (Finset.univ.image inst.start).card + 10
    rw [hrun, hsz]
    dsimp only [Compose.modelOf]
    rw [ite_eq_left hev]
    exact Assemble.as_leastBound_le htb


/-- **A three-colour O(N)-epoch solver** ([Poudel2021FaultTolerant] Theorem 1.1 p. 118, model
§§1.1, 2 pp. 118, 120-122 with f = 0, Lemma 5.7 p. 132): one uniform program with at most three
colours that meets the goal of `model_lights_async_one_axis` within `O(size)` epochs on every
admitted instance with at least three robots. -/
theorem three_colour_solver_exists :
    ∃ u : model_lights_async_one_axis.Algo, ∃ C : ℕ, ∀ w : model_lights_async_one_axis.World,
      model_lights_async_one_axis.admits u w → 3 ≤ model_lights_async_one_axis.team w →
        model_lights_async_one_axis.coloursAt u w ≤ 3 ∧ model_lights_async_one_axis.Solves u w ∧
        model_lights_async_one_axis.timeBounded u w ∧
        model_lights_async_one_axis.time u w ≤
          C * model_lights_async_one_axis.size w + C := by
  exact ⟨ProgramNC.poudelAlgoNC, 10, assembleNC Epochs.epochs_exist SafetyNC.safety Progress.progress⟩

end MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.Solver
