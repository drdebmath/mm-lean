module

public import MobilityMatters.Survey.MutualVisibility.Proofs
public import MobilityMatters.Survey.MutualVisibility.Models.FstaSsync
public import MobilityMatters.Survey.MutualVisibility.Models.Lights
public import MobilityMatters.Survey.MutualVisibility.Models.LightsAsyncOneAxis
public import MobilityMatters.Survey.MutualVisibility.Models.LightsAsyncTime
public import MobilityMatters.Survey.MutualVisibility.Models.LightsSsyncNonrigid

@[expose] public section

/-! Restricted team-two witnesses for finite-time upper bounds. These do not prove
any of the survey's uniform all-team claims. -/

namespace MobilityMatters.Survey.MutualVisibility.TeamTwo

open MobilityMatters.Formalization MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Assemble.Plane.Compose (composeT composeT_claim_exact_of_solver)
open MobilityMatters.Assemble.Plane.SplitCheck (partsOf memoryOf memoryOf_access)

noncomputable section

/-- **A team-two finite-time claim in every fault-free mutual-visibility model.**  For axes
without faults, a mutual-visibility goal on any team, and a body that is fat whenever the
goal uses the fat reading, the uniform model `composeT` of the parts of the axes has a
program that, on instances of exactly two robots, meets the goal with at most `q ≥ 1`
colours in finite time.  The witness is the idle program of two robots
(`Proofs.idleAlgo`, `0` or `1` colours by `Proofs.idle_colours_eq`), an admitted instance
is `Proofs.exists_world_two`, and correctness is `Proofs.idle_two_solves_faultFree`: two
robots at distinct points always see each other.  **DEGENERATE (TEAM 2)**: the agent slot
is `Bound.exact 2`, so this is not a result of the survey on all teams. -/
theorem claim_two (axes : PlaneAxes) (goal : PlaneGoal)
    (hfl : axes.faults = .none) (hfam : goal.family = .mutualVisibility)
    (hteam : goal.team = .any)
    (hfat : goal.visibilityReading = .fat → axes.body = .fat) (q : ℕ) (hq : 1 ≤ q) :
    ClaimT (composeT axes goal (partsOf axes goal) (memoryOf_access _)) (Bound.exact 2)
      (Bound.atMost (fun _ => q)) .finite .finite := by
  apply composeT_claim_exact_of_solver (partsOf axes goal) (memoryOf_access _)
    (Proofs.idleAlgo axes goal 2 (hteam ▸ Proofs.teamOk_two)) q
  · rw [Proofs.idle_colours_eq axes goal hteam]
    split_ifs <;> omega
  · obtain ⟨w, hw⟩ := Proofs.exists_world_two axes goal hteam
    exact ⟨w, hw.symm⟩
  · intro w hw
    exact Proofs.idle_two_solves_faultFree axes goal hfl hfam hteam hfat w hw.symm

/-- `claim_two` for `model_lights` (Lights, SSYNC, rigid): on exactly two robots, at most
two colours and finite time.  **DEGENERATE (TEAM 2)**, not a survey row. -/
theorem lights : ClaimT model_lights (Bound.exact 2) (Bound.atMost (fun _ => 2)) .finite .finite :=
  claim_two axes_lights goal_lights rfl rfl rfl (by decide) 2 (by omega)

/-- `claim_two` for `model_lights_ssync_nonrigid` (Lights, SSYNC, non-rigid): on exactly two
robots, at most three colours and finite time.  **DEGENERATE (TEAM 2)**, not a survey row. -/
theorem nonrigid_three : ClaimT model_lights_ssync_nonrigid (Bound.exact 2) (Bound.atMost (fun _ => 3)) .finite .finite :=
  claim_two axes_lights_ssync_nonrigid goal_lights_ssync_nonrigid rfl rfl rfl (by decide) 3 (by omega)

/-- `claim_two` for `model_lights_ssync_nonrigid` (Lights, SSYNC, non-rigid): on exactly two
robots, at most two colours and finite time.  **DEGENERATE (TEAM 2)**, not a survey row. -/
theorem nonrigid_two : ClaimT model_lights_ssync_nonrigid (Bound.exact 2) (Bound.atMost (fun _ => 2)) .finite .finite :=
  claim_two axes_lights_ssync_nonrigid goal_lights_ssync_nonrigid rfl rfl rfl (by decide) 2 (by omega)

/-- `claim_two` for `model_fsta_ssync` (finite state, SSYNC, non-rigid): on exactly two
robots, at most two states and finite time.  **DEGENERATE (TEAM 2)**, not a survey row. -/
theorem fsta : ClaimT model_fsta_ssync (Bound.exact 2) (Bound.atMost (fun _ => 2)) .finite .finite :=
  claim_two axes_fsta_ssync goal_fsta_ssync rfl rfl rfl (by decide) 2 (by omega)

/-- `claim_two` for `model_lights_async_time` (Lights, ASYNC, rigid; event runs): on exactly
two robots, at most three colours and finite time.  **DEGENERATE (TEAM 2)**, not a survey
row. -/
theorem async_three : ClaimT model_lights_async_time (Bound.exact 2) (Bound.atMost (fun _ => 3)) .finite .finite :=
  claim_two axes_lights_async_time goal_lights_async_time rfl rfl rfl (by decide) 3 (by omega)

/-- `claim_two` for `model_lights_async_time` (Lights, ASYNC, rigid; event runs): on exactly
two robots, at most two colours and finite time.  **DEGENERATE (TEAM 2)**, not a survey
row. -/
theorem async_two : ClaimT model_lights_async_time (Bound.exact 2) (Bound.atMost (fun _ => 2)) .finite .finite :=
  claim_two axes_lights_async_time goal_lights_async_time rfl rfl rfl (by decide) 2 (by omega)

/-- `claim_two` for `model_lights_async_one_axis` (Lights, ASYNC, non-rigid, one axis; event
runs): on exactly two robots, at most three colours and finite time.  **DEGENERATE
(TEAM 2)**, not a survey row. -/
theorem one_axis_three : ClaimT model_lights_async_one_axis (Bound.exact 2) (Bound.atMost (fun _ => 3)) .finite .finite :=
  claim_two axes_lights_async_one_axis goal_lights_async_one_axis rfl rfl rfl (by decide) 3 (by omega)

/-- `claim_two` for `model_lights_async_one_axis` (Lights, ASYNC, non-rigid, one axis; event
runs): on exactly two robots, at most two colours and finite time.  **DEGENERATE
(TEAM 2)**, not a survey row. -/
theorem one_axis_two : ClaimT model_lights_async_one_axis (Bound.exact 2) (Bound.atMost (fun _ => 2)) .finite .finite :=
  claim_two axes_lights_async_one_axis goal_lights_async_one_axis rfl rfl rfl (by decide) 2 (by omega)

end
end MobilityMatters.Survey.MutualVisibility.TeamTwo
