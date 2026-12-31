module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.Program
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): `flipX σ` is injective

Shared helper replacing the identical proofs of `PhaseCertS1Step.p1_flip_inj`,
`PivotsS1Inv.iv_flip_inj` and `PivotsS2Vert.sv_flip_inj`, which stay as thin applications.
New helper, no survey claim.

| source | Lean name | status |
|---|---|---|
| (geometry) reflection `flipX σ`, `σ = ±1`, is injective | `p1_flip_inj` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.Shared.P1FlipInj

open MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program

/-- `flipX σ` is injective for `σ = 1 ∨ σ = -1`. -/
theorem p1_flip_inj {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {x y : P} (h : flipX σ x = flipX σ y) :
    x = y := by
  have h0 : σ * x 0 = σ * y 0 := congrFun (congrArg (fun v : P => (v : Fin 2 → ℝ)) h) 0
  have h1 : x 1 = y 1 := congrFun (congrArg (fun v : P => (v : Fin 2 → ℝ)) h) 1
  ext i
  fin_cases i
  · show x 0 = y 0
    rcases hσ with rfl | rfl <;> linarith
  · exact h1

end MobilityMatters.Survey.MutualVisibility.Shared.P1FlipInj
