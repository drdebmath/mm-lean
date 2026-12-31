module

public import MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.Drain.Defs

@[expose] public section

/-!
# Centralised transformations, variant `sliding`, parallel time: the base row never moves

Hub task #4826 (cleanup of the `Drain` group of hub task #1764). The schedule `Sky.traj` is
defined in `Drain/Defs.lean`: a module on the base row `y = b` is never in transit, so the `if` of
`Sky.traj` always takes its left branch. The four files of the group had each proved this fact
under their own name — `Sky.cn_traj_base` (`Connected.lean`), `Sky.traj_base` (`Final.lean`),
`Sky.mv_traj_base` (`Moves.lean`) and `Sky.sw_traj_base` (`Sweeps.lean`) — with the same two-line
proof. It is stated once here as `Sky.traj_base`; the other three names are thin applications in
their own files, so every old name, statement and model is unchanged.

| Source | Lean name | Status |
|---|---|---|
| schedule definition (`Drain/Defs.lean`, `Sky.traj`); used in `Sky.traj_final` (Prop 14 p. 32) | `Sky.traj_base` | PROVED (elementary: the `if` of `Sky.traj` takes its left branch `p.2 = P.b ∨ t ≤ P.dep p` at every `t`) |
-/

namespace MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.Drain

open MobilityMatters.Assemble.Matter.Centralised.Parallel

/-- A module on the base row (`p.2 = P.b`) never moves: its trajectory `Sky.traj p` is constant
`p` at every time `t`. The shared statement of `Sky.cn_traj_base` (`Connected.lean`),
`Sky.mv_traj_base` (`Moves.lean`) and `Sky.sw_traj_base` (`Sweeps.lean`), and the former
`Sky.traj_base` of `Final.lean`. -/
theorem Sky.traj_base (P : Sky) {p : Cell} (h : p.2 = P.b) (t : ℕ) : P.traj p t = p := by
  unfold Sky.traj
  rw [ite_eq_left (Or.inl h)]

end MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.Drain
