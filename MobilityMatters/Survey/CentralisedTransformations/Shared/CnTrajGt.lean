module

public import MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.Drain.Defs

@[expose] public section

/-!
# Centralised transformations, variant `sliding`, parallel time: trajectory of a departed walker

Hub task #4928 (cleanup of the `Drain` group of hub task #1764). For a walker above the base row after
its departure time, the `if`s of `Sky.traj` (`Drain/Defs.lean`) reduce to the arrival test. The files
`Connected.lean`, `Moves.lean` and `Sweeps.lean` had each proved this under their own name
(`Sky.cn_traj_gt`, `Sky.mv_traj_gt`, `Sky.sw_traj_gt`) with the same two-line proof. It is stated once
here as `Sky.traj_gt`; the three old names are thin applications in their own files.

| Source | Lean name | Status |
|---|---|---|
| schedule definition (`Drain/Defs.lean`, `Sky.traj`); used in Prop 14 p. 32 | `Sky.traj_gt` | PROVED (elementary: the outer `if` of `Sky.traj` takes its right branch) |
-/

namespace MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.Drain

open MobilityMatters.Assemble.Matter.Centralised.Parallel

/-- Trajectory of a walker above the base row after its departure time (`P.dep p < t`): it is at its
target `P.tgt p` once the phase reaches the threshold `P.thr p`, otherwise on the corridor cell of its
column at phase `P.psi p t`. The shared statement of `Sky.cn_traj_gt` (`Connected.lean`),
`Sky.mv_traj_gt` (`Moves.lean`) and `Sky.sw_traj_gt` (`Sweeps.lean`). -/
theorem Sky.traj_gt (P : Sky) {p : Cell} {t : ℕ} (hb : P.b < p.2) (hd : P.dep p < t) :
    P.traj p t = if P.thr p ≤ P.psi p t then P.tgt p else corridor P.b p.1 (P.psi p t) := by
  unfold Sky.traj
  rw [ite_eq_right (by omega)]

end MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.Drain
