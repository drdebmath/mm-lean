module

public import MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.Drain.Defs

@[expose] public section

/-!
# Centralised transformations, variant `sliding`, parallel time: the corridor index advances by one per step

Hub task #4884 (cleanup of the `Drain` group of hub task #1764). The corridor index `Sky.psi` of
`Drain/Defs.lean` is affine in the time `t`, so it grows by exactly one per step. The three files
`Connected.lean`, `Moves.lean` and `Sweeps.lean` had each proved this under their own name
(`Sky.cn_psi_succ`, `Sky.mv_psi_succ`, `Sky.sw_psi_succ`) with the same three-line proof. It is stated
once here as `Sky.psi_succ`; the three old names are thin applications in their own files.

| Source | Lean name | Status |
|---|---|---|
| schedule definition (`Drain/Defs.lean`, `Sky.psi`); used in Prop 14 p. 32 | `Sky.psi_succ` | PROVED (elementary: unfold `Sky.psi`, push the cast, `ring`) |
-/

namespace MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.Drain

/-- The corridor index `Sky.psi` of a cell advances by exactly one per time step. The shared statement
of `Sky.cn_psi_succ` (`Connected.lean`), `Sky.mv_psi_succ` (`Moves.lean`) and `Sky.sw_psi_succ`
(`Sweeps.lean`). -/
theorem Sky.psi_succ (P : Sky) (p : Cell) (t : ℕ) : P.psi p (t + 1) = P.psi p t + 1 := by
  unfold Sky.psi
  push_cast
  ring

end MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.Drain
