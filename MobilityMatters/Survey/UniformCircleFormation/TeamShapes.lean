module

public import MobilityMatters.Survey.UniformCircleFormation.Proofs
public import MobilityMatters.Survey.UniformCircleFormation.Models.FatAsyncLimited
public import MobilityMatters.Survey.UniformCircleFormation.Models.FatSsync
public import MobilityMatters.Survey.UniformCircleFormation.Models.OpaqueLights
public import MobilityMatters.Survey.UniformCircleFormation.Models.OpaqueLightsFsync
public import MobilityMatters.Survey.UniformCircleFormation.Models.Ssync
public import MobilityMatters.Survey.PatternFormation.Models.Assumptions.OpaqueLights
public import MobilityMatters.Survey.UniformCircleFormation.Models.Assumptions.FatSsync
public import MobilityMatters.Survey.UniformCircleFormation.Models.Assumptions.FatAsyncLimited
public import MobilityMatters.Survey.UniformCircleFormation.Models.Assumptions.Ssync
public import MobilityMatters.Survey.UniformCircleFormation.Models.Assumptions.Async
public import MobilityMatters.Survey.UniformCircleFormation.Models.Assumptions.OpaqueLightsFsync
public import MobilityMatters.Survey.UniformCircleFormation.Models.Assumptions.OpaqueLights

@[expose] public section

/-! # UniformCircleFormation: team-from-instance models

The generated models use a single program for the instance's team. The aliases and
restatements below expose the migrated statements alongside their team classes. -/

namespace MobilityMatters.Survey.UniformCircleFormation.TeamShapes

open MobilityMatters.Formalization MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models

/-- Team-from-instance alias of the generated `model_async` (asynchronous scheduler); the `Model` is unchanged, only its use through `ClaimT` is new. -/
noncomputable def model_async_T : Model := model_async
/-- Team-from-instance alias of the generated `model_ssync` (semi-synchronous scheduler); the `Model` is unchanged. -/
noncomputable def model_ssync_T : Model := model_ssync
/-- Team-from-instance alias of the generated `model_opaque_lights` (opaque robots with lights); the `Model` is unchanged. -/
noncomputable def model_opaque_lights_T : Model := model_opaque_lights
/-- Team-from-instance alias of the generated `model_opaque_lights_fsync` (opaque robots with lights, fully synchronous scheduler); the `Model` is unchanged. -/
noncomputable def model_opaque_lights_fsync_T : Model := model_opaque_lights_fsync
/-- Team-from-instance alias of the generated `model_fat_ssync` (fat robots, semi-synchronous scheduler); the `Model` is unchanged. -/
noncomputable def model_fat_ssync_T : Model := model_fat_ssync
/-- Team-from-instance alias of the generated `model_fat_async_limited` (fat robots, asynchronous scheduler with limited visibility); the `Model` is unchanged. -/
noncomputable def model_fat_async_limited_T : Model := model_fat_async_limited

/-! The previous team-two witnesses were already withdrawn from the generated
models, whose team axis requires at least three. These propositions require one
program across their stated teams and remain STATED ONLY. Flocchini's exclusion
of team four is encoded in the instance-dependent team bound. The sources' extra
inputs (such as a given side, centre or radius) still need model support. -/
namespace ClaimsT

/-- Flocchini 2017 (uniform circle formation, async), STATED ONLY. `ClaimT model_async_T`: some single algorithm `alg` and the constant `C` existentially quantified inside `ClaimT` solve every world whose team size `model_async_T.team w` is at least `if team w = 4 then 5 else 3` (so at least three, and team four is excluded), with at most `0` colours, finite bits and finite time. The conclusion is the bound `Bound.atMost (fun _ => 0)` on colours. -/
def obligation_Flocchini2017Uniform_async_0 : Prop :=
  ClaimT model_async_T
    (Bound.atLeast (fun w => if model_async_T.team w = 4 then 5 else 3))
    (Bound.atMost (fun _ => 0)) .finite .finite
/-- Mamino 2016 (square formation, async), STATED ONLY. `ClaimT model_async_T`: one algorithm covers exactly the teams of size `Bound.exact 4`, with at most `0` colours, finite bits and finite time. -/
def obligation_Mamino2016Square_async_1 : Prop :=
  ClaimT model_async_T (Bound.exact 4) (Bound.atMost (fun _ => 0)) .finite .finite
/-- `ColourComplexityIsT model_async_T 0 (Bound.atLeast (fun _ => 3))`: on teams of size at least three, `0` colours suffice for one algorithm (`ClaimT` with `Bound.atMost (fun _ => 0)`). The lower-bound half of `ColourComplexityIsT` at `c = 0` (every solving algorithm uses at least `0` colours on some covered world) is vacuous, so the content is the upper bound. STATED ONLY. -/
def obligation_optimal_colours_async : Prop := ColourComplexityIsT model_async_T 0 (Bound.atLeast (fun _ => 3))
/-- Dieudonne 2008 (circle formation, ssync), STATED ONLY. `ClaimTOn model_ssync_T P`: one algorithm covers teams of size at least three, restricted to worlds with `team w ≠ 4`, `≠ 6` and `≠ 8` (the predicate `P`), with at most `0` colours, finite bits and finite time. -/
def obligation_Dieudonne2008Circle_ssync_0 : Prop :=
  ClaimTOn model_ssync_T
    (fun w => model_ssync_T.team w ≠ 4 ∧ model_ssync_T.team w ≠ 6 ∧ model_ssync_T.team w ≠ 8)
    (Bound.atLeast (fun _ => 3)) (Bound.atMost (fun _ => 0)) .finite .finite
/-- `ColourComplexityIsT model_ssync_T 0 (Bound.atLeast (fun _ => 3))`: on teams of size at least three in the semi-synchronous model, `0` colours suffice for one algorithm. The lower-bound half of `ColourComplexityIsT` at `c = 0` (every solving algorithm uses at least `0` colours on some covered world) is vacuous, so the content is the upper bound. STATED ONLY. -/
def obligation_optimal_colours_ssync : Prop := ColourComplexityIsT model_ssync_T 0 (Bound.atLeast (fun _ => 3))
/-- Feletti 2023 (schedulers, opaque lights), STATED ONLY. `ClaimT model_opaque_lights_T`: one algorithm covers teams of size at least three, with `Bound.bigO (fun _ => 1)` colours, finite bits and time `Bound.bigO (fun w => model_opaque_lights_T.size w)`, i.e. linear in the instance size. -/
def obligation_Feletti2023Schedulers_opaque_lights_0 : Prop :=
  ClaimT model_opaque_lights_T (Bound.atLeast (fun _ => 3)) (Bound.bigO (fun _ => 1)) .finite
    (Bound.bigO (fun w => model_opaque_lights_T.size w))
def obligation_Feletti2023Log_opaque_lights_1 : Prop :=
  ClaimT model_opaque_lights_T (Bound.atLeast (fun _ => 3)) (Bound.bigO (fun _ => 1)) .finite
    (Bound.bigO (fun w => Nat.log2 (model_opaque_lights_T.size w)))
def obligation_Pattanayak2024TimeColor_opaque_lights_2 : Prop :=
  (∀ x : ℕ, 1 ≤ x → ClaimT model_opaque_lights_T (Bound.atLeast (fun _ => 3))
    (Bound.bigO (fun w => Nat.ceil (((model_opaque_lights_T.team w : ℕ) : ℝ) ^ ((1 : ℝ) / 2 ^ x))))
    .finite (Bound.bigO (fun _ => x))) ∧
  ClaimT model_opaque_lights_T (Bound.atLeast (fun _ => 3)) (Bound.bigO (fun w => 1)) .finite
    (Bound.bigO (fun w => Nat.log2 (Nat.log2 (model_opaque_lights_T.team w))))
def obligation_Feletti2024Optimal_opaque_lights_3 : Prop :=
  ClaimT model_opaque_lights_T (Bound.atLeast (fun _ => 3)) (Bound.bigO (fun _ => 1)) .finite
    (Bound.bigO (fun _ => 1))
def obligation_Feletti2018Opaque_opaque_lights_fsync_0 : Prop :=
  ClaimT model_opaque_lights_fsync_T (Bound.atLeast (fun _ => 3)) (Bound.bigO (fun _ => 1)) .finite
    (Bound.bigO (fun _ => 1))

end ClaimsT

/-- The instance-dependent team class requires at least three and excludes team four. -/
theorem async_team_class (u : model_async_T.Algo) (w : model_async_T.World) (C : ℕ) :
    (Bound.atLeast (fun w => if model_async_T.team w = 4 then 5 else 3)).teamIn C w
      (model_async_T.teamAt u w) ↔ 3 ≤ model_async_T.team w ∧ model_async_T.team w ≠ 4 := by
  change (if w.1.1 = 4 then 5 else 3) ≤ w.1.1 ↔ 3 ≤ w.1.1 ∧ w.1.1 ≠ 4
  split <;> omega

/-! The restatements agree definitionally with the generated obligations. -/

example : ClaimsT.obligation_Flocchini2017Uniform_async_0 =
    Claims.uniform_circle_formation.obligation_Flocchini2017Uniform_async_0 model_async
      model_async_assumptions := rfl

example : ClaimsT.obligation_Mamino2016Square_async_1 =
    Claims.uniform_circle_formation.obligation_Mamino2016Square_async_1 model_async
      model_async_assumptions := rfl

example : ClaimsT.obligation_optimal_colours_async =
    Claims.uniform_circle_formation.obligation_optimal_colours_async model_async
      model_async_assumptions := rfl

example : ClaimsT.obligation_Dieudonne2008Circle_ssync_0 =
    Claims.uniform_circle_formation.obligation_Dieudonne2008Circle_ssync_0 model_ssync
      model_ssync_assumptions := rfl

example : ClaimsT.obligation_optimal_colours_ssync =
    Claims.uniform_circle_formation.obligation_optimal_colours_ssync model_ssync
      model_ssync_assumptions := rfl

example : ClaimsT.obligation_Feletti2023Schedulers_opaque_lights_0 =
    Claims.uniform_circle_formation.obligation_Feletti2023Schedulers_opaque_lights_0 model_opaque_lights
      model_opaque_lights_assumptions := rfl

example : ClaimsT.obligation_Feletti2023Log_opaque_lights_1 =
    Claims.uniform_circle_formation.obligation_Feletti2023Log_opaque_lights_1 model_opaque_lights
      model_opaque_lights_assumptions := rfl

example : ClaimsT.obligation_Pattanayak2024TimeColor_opaque_lights_2 =
    Claims.uniform_circle_formation.obligation_Pattanayak2024TimeColor_opaque_lights_2 model_opaque_lights
      model_opaque_lights_assumptions := rfl

example : ClaimsT.obligation_Feletti2024Optimal_opaque_lights_3 =
    Claims.uniform_circle_formation.obligation_Feletti2024Optimal_opaque_lights_3 model_opaque_lights
      model_opaque_lights_assumptions := rfl

example : ClaimsT.obligation_Feletti2018Opaque_opaque_lights_fsync_0 =
    Claims.uniform_circle_formation.obligation_Feletti2018Opaque_opaque_lights_fsync_0 model_opaque_lights_fsync
      model_opaque_lights_fsync_assumptions := rfl

end MobilityMatters.Survey.UniformCircleFormation.TeamShapes
