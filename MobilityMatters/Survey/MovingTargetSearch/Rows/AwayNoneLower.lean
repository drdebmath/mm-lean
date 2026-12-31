module

public import MobilityMatters.Survey.MovingTargetSearch.Models.LineOneAwayNone
public import MobilityMatters.Survey.MovingTargetSearch.Models.Assumptions.LineOneAwayNone
public import MobilityMatters.Formalization.Bound.MovingTargetSearch.LineOneAwayNone
public import MobilityMatters.Survey.MovingTargetSearch.Shared.AwayUnknownSpeedPath

@[expose] public section

/-!
# One robot on the line, target moving away, nothing known: no ratio in `O(M^{4-ε})` (`line_one_away_none`)

[Coleman2024Linear], end of Section 3 (p. 18, also Section 1.3, p. 4): "the lower bound in the case
where d is known extends trivially to the case where d is unknown, yielding that no strategy A could
satisfy CR_A(u, d) ∈ O(u^{4-ε}), for any constant ε > 0".  The paper's `u` is the evasiveness
`M = 1/(1-v)` of a target of speed `v`; the case of known `d` is Theorem 1 (p. 5).

**The reading.**  The row fixes the value of `d ≥ 1` and lets `M → ∞`; the adversary chooses the side.
The strategy knows neither `d` nor the speed.  This is stronger than a bound uniform in `d`.  The
ratio is the claimed ratio `alg.T`, within which the strategy must capture.  No case is excluded.

**The proof.**  A strategy that knows nothing is also a strategy for known `d`, one that ignores `d`
(`admissible_distance_of_none`): the well-formed instances are the same, and causality is asked of
more pairs of instances when nothing is known.  So the argument for known `d`
(`RowsLineOneAwayDistance.ratio_false`, in `Shared/AwayUnknownSpeedPath.lean`) applies.  That
argument treats every admissible strategy, not only zigzags; its recursion of the catching times is
`RowsLineOneAwayDistance.step_back`.

## Status

| source | Lean name | status |
|---|---|---|
| [Coleman2024Linear] Section 1.3, p. 4, and end of Section 3, p. 18: not `O(M^{4-ε})`, `d` unknown | `obligation_lb_Coleman2024Linear_line_one_away_none_0` | PROVED (no hypothesis beyond the row's) |
| [Coleman2024Linear] p. 18, "extends trivially" | `admissible_distance_of_none` | PROVED (hypothesis: `Admissible axes_line_one_away_none alg`) |
-/

namespace MobilityMatters.Survey.MovingTargetSearch.AwayNoneLower

open MobilityMatters.Formalization
open MobilityMatters.Assemble.MovingTarget
open MobilityMatters.Survey.MovingTargetSearch.Models
open MobilityMatters.Survey.MovingTargetSearch.RowsLineOneAwayDistance (adv adv_wf ratio_false)

/-- A strategy that knows nothing is a strategy for known distance that ignores the distance. -/
theorem admissible_distance_of_none {alg : MTStrategy}
    (h : Admissible axes_line_one_away_none alg) :
    Admissible axes_line_one_away_distance alg := by
  obtain ⟨hk, hstart, hspeed, hstar, hcomm⟩ := h
  refine ⟨hk, hstart, hspeed, hstar, fun w w' hw hw' hsame => ?_⟩
  exact hcomm w w' hw hw' ⟨hsame.1, hsame.2.1,
    fun h => by simp [axes_line_one_away_none, knowsDistance] at h,
    fun h => by simp [axes_line_one_away_none, knowsSpeed] at h⟩

/-- **[Coleman2024Linear], Section 1.3 (p. 4) and end of Section 3 (p. 18)**: one robot on the line
that knows neither the distance `d` nor the speed `u` of a target moving away has no competitive
ratio in `O((1/(1-u))^{4-ε})`, for any `ε > 0` and any fixed `d`. -/
theorem obligation_lb_Coleman2024Linear_line_one_away_none_0 :
    Claims.moving_target_search.obligation_lb_Coleman2024Linear_line_one_away_none_0_at_model := by
  rintro ε hε algS hsolve ⟨w₀, hw₀⟩ - - ⟨C, X₀, hC⟩
  have hd : 1 ≤ w₀.d := hw₀.2.2.2.1
  have hk1 : algS.1.k = 1 := algS.2.1
  refine ratio_false (C := C) (X₀ := X₀) (admissible_distance_of_none algS.2) hd hε
    (fun r hr M hM => hsolve ⟨adv w₀.d r M, adv_wf hd hr hM⟩ hk1.symm) ?_
  intro r hr M hM hMX
  have hev : 1 / (1 - (1 - 1 / M)) = M := by
    have : 0 < M := by linarith
    field_simp; ring
  have h := hC ⟨adv w₀.d r M, adv_wf hd hr hM⟩ hk1.symm trivial rfl
    (show X₀ ≤ 1 / (1 - (1 - 1 / M)) by rw [hev]; exact hMX)
  change algS.1.T (adv w₀.d r M) ≤ C * (1 / (1 - (1 - 1 / M))) ^ (4 - ε) at h
  rwa [hev] at h

end MobilityMatters.Survey.MovingTargetSearch.AwayNoneLower
