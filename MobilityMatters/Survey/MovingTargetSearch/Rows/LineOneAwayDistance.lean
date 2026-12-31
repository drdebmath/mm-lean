module

public import MobilityMatters.Survey.MovingTargetSearch.Models.LineOneAwayDistance
public import MobilityMatters.Survey.MovingTargetSearch.Models.Assumptions.LineOneAwayDistance
public import MobilityMatters.Formalization.Bound.MovingTargetSearch.LineOneAwayDistance
public import MobilityMatters.Survey.MovingTargetSearch.Shared.AwayUnknownSpeedPath

@[expose] public section

/-!
# One robot on the line, target moving away, `d` known: no ratio in `O(M^{4-ε})` (`line_one_away_distance`)

[Coleman2024Linear], Theorem 1 (p. 5): "In the case where initial distance d is known but speed v
is unknown, no strategy A can satisfy CR_A(u) ∈ O(u^{4-ε}), for any constant ε > 0", where the
paper's `u` is the evasiveness `M = 1/(1-v)` of a target of speed `v`.

**The proof.**  Fix the known distance `d` and a strategy with ratio `≤ C M^k`, `k < 4`, for all
`M ≥ X₀`.

1. **The common trajectory** (`exists_path`).  A target of evasiveness `M` cannot be met before the
   time `d M`.  So the runs with very fast targets agree on longer and longer time intervals, and
   define one path `x : [0,∞) → ℝ` of unit speed.  By causality `x` meets every target no later than
   the strategy captures it.
2. **The caught evasiveness** (`ev`).  At time `s` the path stands on the target of side `σ` and
   evasiveness `s / (d + s - σ x(s))`.  If the path is on side `-σ` at time `s` and catches the
   evasiveness `N` on side `σ` at a time `t ≥ s`, then `N s ≤ t` (`ev_cross`; this replaces
   Lemmas 1 to 3 of the paper).
3. **One step back** (`step_back`).  From a time `t` on side `-σ` go back to the time `s ≤ t` at which
   the evasiveness `F` caught on side `σ` during `[0,t]` is largest.  A target of evasiveness
   slightly above `F` is caught only after `t`, so `M t ≤ C d M^{k+1}`, and `t = O(F^k)`.
4. **The contradiction** (`chain_false`, `path_false`).  In logarithms, consecutive times `A ≥ L ≥ L'` of
   the chain satisfy `L' ≤ L - q A` with `q > 1/4`; the quotient `L/A` falls by a constant `η > 0`
   at each step, which is impossible after `⌈1/η⌉` steps when the first time is large.  This is
   the role of Lemma 4 of the paper (after Beck and Newman).

The steps are in `Shared/AwayUnknownSpeedPath.lean`, which the row `line_one_away_none` also uses.

**Differences from the source's proof** (not from its statement).  The paper reduces to zigzag
strategies by citing the literature; here every admissible strategy of the model is treated
directly.  The paper's infinite sequence is replaced by a finite chain that runs back in time.

**Model reading** (audit, hub task 282, accepted): `d ≥ 1`; the speed `0` is admitted (irrelevant
here, as `M → ∞`); the ratio is `cost = T w`, with capture by `T w * d/(1-u)`.  The row fixes `d`,
which is stronger than a bound uniform in `d`.  No case is excluded.

`continuousOn_of_speed`, `abs_coord_le` and the first-meeting argument in `exists_path` restate, for one
robot, `Proofs.speed_continuousOn`, `Proofs.abs_coord_le_dist` and `Proofs.first_meeting`: those files import
every model of the family, so their import closure is above the budget of 60.  These helpers, and every
lemma named below except the row, are in the shared file, in the namespace of this file.

## Status

| source | Lean name | status |
|---|---|---|
| [Coleman2024Linear] Thm 1, p. 5: not `O(M^{4-ε})`, `d` known | `obligation_lb_Coleman2024Linear_line_one_away_distance_0` | **PROVED** |
| [Coleman2024Linear] Lemmas 1-3, p. 5-6 (role of) | `ev_cross`, `step_back` | **PROVED** (for every path, not only zigzags; not the paper's statements) |
| [Coleman2024Linear] Lemma 4, p. 7 (role of) | `chain_false` | **PROVED** (finite form; not the paper's statement) |
-/

namespace MobilityMatters.Survey.MovingTargetSearch.RowsLineOneAwayDistance

open MobilityMatters.Formalization
open MobilityMatters.Search
open MobilityMatters.Assemble.MovingTarget
open MobilityMatters.Assemble.Search (dist_line)
open MobilityMatters.Survey.MovingTargetSearch.Models

/-! ## The row -/

/-- **[Coleman2024Linear], Theorem 1 (p. 5)**: one robot on the line that knows the distance `d` of
a target moving away, but not its speed `u`, has no competitive ratio in `O((1/(1-u))^{4-ε})`,
for any `ε > 0`. -/
theorem obligation_lb_Coleman2024Linear_line_one_away_distance_0 :
    Claims.moving_target_search.obligation_lb_Coleman2024Linear_line_one_away_distance_0_at_model := by
  rintro ε hε algS hsolve ⟨w₀, hw₀⟩ - - ⟨C, X₀, hC⟩
  have hd : 1 ≤ w₀.d := hw₀.2.2.2.1
  have hk1 : algS.1.k = 1 := algS.2.1
  refine ratio_false (C := C) (X₀ := X₀) algS.2 hd hε
    (fun r hr M hM => hsolve ⟨adv w₀.d r M, adv_wf hd hr hM⟩ hk1.symm) ?_
  intro r hr M hM hMX
  have hev : 1 / (1 - (1 - 1 / M)) = M := by
    have : 0 < M := by linarith
    field_simp; ring
  have h := hC ⟨adv w₀.d r M, adv_wf hd hr hM⟩ hk1.symm trivial rfl
    (show X₀ ≤ 1 / (1 - (1 - 1 / M)) by rw [hev]; exact hMX)
  change algS.1.T (adv w₀.d r M) ≤ C * (1 / (1 - (1 - 1 / M))) ^ (4 - ε) at h
  rwa [hev] at h

end MobilityMatters.Survey.MovingTargetSearch.RowsLineOneAwayDistance
