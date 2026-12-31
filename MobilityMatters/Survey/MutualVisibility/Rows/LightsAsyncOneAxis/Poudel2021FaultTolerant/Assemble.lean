module

public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.Program
public import MobilityMatters.Survey.MutualVisibility.Shared.LeastboundLe

@[expose] public section

/-!
# Mutual visibility, Lights ASYNC one axis: the model-level solver statement from the per-run ones

Stub of hub task #1722 (split).  Status: `assemble` PROVED (hub task #1729), from the per-run
statements `EpochsStmt`, `SafetyStmt`, `ProgressStmt` (hypotheses).

Unfolds `model_lights_async_one_axis` (`composeT`, the event branch, `Parts.events`, the goal
`.terminating`) for `Program.poudelAlgo`: colours `3`, `Solves` from `EpochsStmt`, `SafetyStmt`,
`ProgressStmt`, `timeBounded` and `time ≤ 10 size + 10` (`size = team` on injective starts).

Proof: on a world of team `k` the team-free program runs as `poudelProg.run k` (`TeamOk` from the
world); the scheduler routes the event branch (`eventGuard`, `atomicAsync = false`); without
faults the goal of an admitted run is `mutualVisibilityFrom .terminating univ` from the time `T`
ending `10 k + 10` epochs (which exist by `EpochsStmt`): no collision (`SafetyStmt`), stillness and
mutual visibility from `T` (`ProgressStmt`).  The same gives the time bound `10 k + 10`, and `size`
is `k` because starts are injective.
-/

namespace MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.Assemble

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.Program

/-- The least bound is at most every bound (thin application of `Shared.leastBound_le_of`, task 6552). -/
theorem as_leastBound_le {B : ℕ → Prop} {m : ℕ} (h : B m) : Compose.leastBound B ≤ m :=
  Shared.leastBound_le_of h

/-- **The model-level statement** from the per-run statements, with `C = 10`. -/
theorem assemble (hE : EpochsStmt) (hS : SafetyStmt) (hP : ProgressStmt) :
    ∀ w : model_lights_async_one_axis.World,
      model_lights_async_one_axis.admits poudelAlgo w → 3 ≤ model_lights_async_one_axis.team w →
        model_lights_async_one_axis.coloursAt poudelAlgo w ≤ 3 ∧
        model_lights_async_one_axis.Solves poudelAlgo w ∧
        model_lights_async_one_axis.timeBounded poudelAlgo w ∧
        model_lights_async_one_axis.time poudelAlgo w ≤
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
        goal_lights_async_one_axis rfl) poudelAlgo () k =
      ⟨k, poudelProg.run k, poudelAlgo.2 k hT⟩ := by
    unfold Compose.uniformRun
    exact dite_eq_left hT
  have htb : (parts_lights_async_one_axis.events axes_lights_async_one_axis).timeBound k
      (poudelProg.run k) ⟨k, inst⟩ (10 * k + 10) := by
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
          goal_lights_async_one_axis rfl) poudelAlgo () k).2.1.c ≤ 3
    rw [hrun]
    show poudelProg.c ≤ 3
    exact le_of_eq poudelProg_c
  · show (Compose.modelOf axes_lights_async_one_axis goal_lights_async_one_axis
        (parts_lights_async_one_axis.readings axes_lights_async_one_axis
          goal_lights_async_one_axis)).Solves
      (Compose.uniformRun axes_lights_async_one_axis goal_lights_async_one_axis
        (parts_lights_async_one_axis.readings axes_lights_async_one_axis goal_lights_async_one_axis)
        (parts_lights_async_one_axis.admitsIdle axes_lights_async_one_axis
          goal_lights_async_one_axis rfl) poudelAlgo () k) ⟨⟨k, inst⟩, hwf⟩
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
          goal_lights_async_one_axis rfl) poudelAlgo () k) ⟨⟨k, inst⟩, hwf⟩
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
          goal_lights_async_one_axis rfl) poudelAlgo () k) ⟨⟨k, inst⟩, hwf⟩ ≤
        10 * (Finset.univ.image inst.start).card + 10
    rw [hrun, hsz]
    dsimp only [Compose.modelOf]
    rw [ite_eq_left hev]
    exact as_leastBound_le htb

end MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.Assemble
