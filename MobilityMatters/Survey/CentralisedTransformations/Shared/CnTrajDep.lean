module

public import MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.Drain.Defs

@[expose] public section

/-!
# Centralised transformations, variant `sliding`, parallel time: a walker has not left before its departure

Hub task #4909 (cleanup of the `Drain` group of hub task #1764). The schedule `Sky.traj` is defined in
`Drain/Defs.lean`: for `t ≤ P.dep p` the `if` of `Sky.traj` takes its left branch. The files
`Connected.lean`, `Moves.lean` and `Sweeps.lean` had each proved this under their own name
(`Sky.cn_traj_dep`, `Sky.mv_traj_dep`, `Sky.sw_traj_dep`) with the same three-line proof. It is stated
once here as `Sky.traj_dep`; the three old names are thin applications in their own files.

| Source | Lean name | Status |
|---|---|---|
| schedule definition (`Drain/Defs.lean`, `Sky.traj`); used in Prop 14 p. 32 | `Sky.traj_dep` | PROVED (elementary: the `if` of `Sky.traj` takes its left branch `p.2 = P.b ∨ t ≤ P.dep p`) |
-/

namespace MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.Drain

open MobilityMatters.Assemble.Matter.Centralised.Parallel

/-- A walker has not left its start before its departure time: for `t ≤ P.dep p` the trajectory
`Sky.traj p t` is still `p`. The shared statement of `Sky.cn_traj_dep` (`Connected.lean`),
`Sky.mv_traj_dep` (`Moves.lean`) and `Sky.sw_traj_dep` (`Sweeps.lean`). -/
theorem Sky.traj_dep (P : Sky) {p : Cell} {t : ℕ} (h : t ≤ P.dep p) : P.traj p t = p := by
  unfold Sky.traj
  rw [ite_eq_left (Or.inr h)]

end MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.Drain
