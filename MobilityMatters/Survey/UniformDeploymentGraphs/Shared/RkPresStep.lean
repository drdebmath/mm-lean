module

public import MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5GProtocol

@[expose] public section

/-!
# Shared: the protocol step keeps the rank (hub task #4992)

One proof of `(pStepS k s v).1.rk = s.rk` for the gathered-phase protocol of
`KnowsKT5GProtocol`, shared by `KnowsKT5GLockstep` (`pStepS_rk`), `KnowsKT5GComplete`
(`rk_pres_step`) and `KnowsKT5GMoves` (`gm_step_rank`), which keep their names as thin
applications. No new survey claim.

| Source | Lean name | Status |
| --- | --- | --- |
| helper: the minor's step keeps the rank | `wStep_rk` | PROVED |
| helper: a major's step keeps the rank | `mStep_rk` | PROVED |
| helper: the protocol step keeps the rank | `pStepS_rk` | PROVED |
-/

namespace MobilityMatters.Survey.UniformDeploymentGraphs.Shared.RkPresStep

open MobilityMatters.Assemble.UniformDeployment
open MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5GProtocol

/-- The minor's step keeps the rank: `wStep` rewrites `t`, the mode and the sweep counters
through `tokStart`/`tokMove`, and never touches `rk`. -/
theorem wStep_rk (k : ℕ) (s : PSt) (v : View) : (wStep k s v).1.rk = s.rk := by
  unfold wStep
  split
  · rfl
  · split <;> dsimp only [tokStart, tokMove] <;> (try split_ifs) <;> rfl

set_option maxHeartbeats 2000000 in
/-- A major's step keeps the rank: each mode branch of `mStep` rebuilds the record with
`tokStart`, `tokMove`, `tellStart` or `tellStep`, which read `rk` only to choose the move. -/
theorem mStep_rk (k : ℕ) (s : PSt) (v : View) : (mStep k s v).1.rk = s.rk := by
  obtain h | h | h | h : s.mode = 0 ∨ s.mode = 1 ∨ s.mode = 2 ∨ 3 ≤ s.mode := by omega
  all_goals unfold mStep
  · simp (config := {zeta := false}) only [h]
    dsimp only [tokStart, tokMove, tellStart]
    split_ifs <;> rfl
  · simp (config := {zeta := false}) only [h]
    dsimp only [tellStart]
    split_ifs <;> rfl
  · simp (config := {zeta := false}) only [h]
    dsimp only [tellStep]
    split_ifs <;> rfl
  · split
    · omega
    · omega
    · omega
    · rfl

/-- The protocol step keeps the rank: rank `0` steps by `wStep`, every other rank by `mStep`,
and both preserve `rk`. -/
theorem pStepS_rk (k : ℕ) (s : PSt) (v : View) : (pStepS k s v).1.rk = s.rk := by
  unfold pStepS
  split_ifs
  · exact wStep_rk k s v
  · exact mStep_rk k s v

end MobilityMatters.Survey.UniformDeploymentGraphs.Shared.RkPresStep
