module

public import MobilityMatters.Survey.MovingTargetSearch.ColemanAwayNone
public import MobilityMatters.Formalization.Claims.MovingTargetSearch.LineOneAwayDistance
public import MobilityMatters.Formalization.Claims.MovingTargetSearch.LineOneAwayNone

@[expose] public section

/-!
# Coleman et al. 2024: the two exact generated upper-bound rows

Source: Coleman2024Linear, *Linear Search for an Escaping Target with Unknown
Speed*. Page numbers below are the printed PDF pages. The paper's evasiveness
is E=1/(1-u); here u denotes target speed, with 0≤u<1 and initial distance d≥1.
One unit-speed robot starts at the origin; target side and speed are unknown.

Distance known: the trajectory depends only on d. The exact generated ratio
bound is 9 for u≤3/4 and
56.18*(1-u)^(-4+(log₂ log₂(1/(1-u)))^(-2)) otherwise.
Nothing known: the trajectory uses scale 1, independent of d, u and side.
Writing D=d/(1-u), the exact generated bound is 1+8/d for D≤4 and
1+(56.18*D^(4-(log₂ log₂ D)^(-2))-1)/d otherwise.
All logarithms in these bounds have base 2.

Names in the table are in this namespace; helpers live in the lemma files ColemanAwaySharp, ColemanAwayBounds, ColemanAwayEngine and ColemanAwayNone (imported through ColemanAwayNone). Their header tables describe
the completed proofs and their source scope.

| Source (Coleman2024Linear) | Lean name | Status |
| --- | --- | --- |
| Algorithm 1, p.9; Lemma 2, p.6: guesses and return recurrence | guess, returnTime, SourcePlan | DEFINED |
| Lemma 7, p.10: product bound | returnTime_product_bound | PROVED |
| Lemma 8, p.11: summation by parts | summation_by_parts | PROVED |
| Theorem 2 proof, pp.14–16, signed square-root estimate | sqrt_second_lower, sharp_base, weighted_sqrt_sharp | PROVED by algebra and induction |
| Theorem 2 proof, pp.13–17: envelope (2.14) on pp.13–16; constants, monotonicity and initial rounds on pp.15–17 | constant_bound, envelope_mono, returnTime_sharp_bound, round_bound, speedBound_eq | PROVED |
| Algorithm 1, p.9; Lemmas 5–6, pp.9–10: trajectory and capture bound | exists_sourcePlan, source_outward, distance_engine | PROVED |
| Algorithm 2, p.18; Theorem 3, p.18: fixed scale and improved ratio (Lemma 11 not formalised) | none_outward, none_engine | PROVED for this trajectory |
| Theorem 2, p.9, upper bounds from (2.9)–(2.10), without the equality 9 | Rows.obligation_Coleman2024Linear_line_one_away_distance_1 | PROVED: exact generated upper-bound row |
| Theorem 3, p.18, upper bound (3.1) | Rows.obligation_Coleman2024Linear_line_one_away_none_1 | PROVED: exact generated upper-bound row |
| Theorem 1, p.5: asymptotic lower bound | — | NOT FORMALISED here |

Where the bounds come from: returnTime_one=8 and parity selection give 9.
The large-E exponent comes from weighted_sqrt_sharp and loglog_guess_lower,
combined with returnTime_product_bound. Unlike the source's intermediate
36*2^0.642 estimate, our product bound gives 32*2^(321/500)≤56<56.18;
constant_bound certifies this in Lean. For the initial large-E rounds,
guess_one_le≤200 gives 18*guess 1-7≤3593<56.18*4^3=3595.52.
Monotonicity extends these bounds to every E>4. Capture on the outward leg
has ratio 1+returnTime guess n in distance_engine. At fixed scale 1,
none_engine proves ratio 1+returnTime guess n/d directly, giving both
nothing-known branches from the same round bound. No bound is assumed as a
strategy charge: admissibility and an actual meeting time are proved.

The two final theorem types are the generated obligations applied to their
generated models, with the assumptions equality discharged by rfl and no extra
hypotheses. Each row supplies a well-formed witness d=1, u=0, positive side,
one robot, two rays, so its domain is inhabited. Both are RClaimAt upper bounds;
no lower-bound-shaped survey row is submitted. The internal analytic lower
estimate weighted_sqrt_sharp is non-vacuous at i=1 (sharp_base).

Not formalised here: Theorem 1 and the other papers' lower bounds, a matching
lower bound establishing the equality 9 in source (2.9), general Lemmas 9–10
for every difference order, or Lemma 11 for arbitrary strategies. The needed
sharp estimate is proved directly by induction rather than reproducing all
three summations. No source discrepancy is claimed. The robot follows a fixed
zigzag even after capture; the engine goal requires a meeting.
-/

namespace MobilityMatters.Survey.MovingTargetSearch.ColemanAway

open MobilityMatters.Formalization
open MobilityMatters.Assemble.MovingTarget
open MobilityMatters.Survey.MovingTargetSearch.Models

namespace Rows

/-- Upper-bound row for the line, one robot, target one away, distance known: the generated
obligation `Claims.moving_target_search.obligation_Coleman2024Linear_line_one_away_distance_1`
holds for `model_line_one_away_distance`, with the assumptions equality discharged by `rfl`.
The witness is `lineStrategy 1 (fun w => p w.d) (fun w => speedBound w.u)`, built from the
source plan `p` given by `exists_sourcePlan`; admissibility and capture come from
`distance_engine`. The domain is shown inhabited by the instance d=1, u=0 (`w`), and each
well-formed instance is captured within the stated bound `speedBound w.u`. -/
theorem obligation_Coleman2024Linear_line_one_away_distance_1 :
    Claims.moving_target_search.obligation_Coleman2024Linear_line_one_away_distance_1
      model_line_one_away_distance (by rfl) := by
  obtain ⟨p, hp⟩ := exists_sourcePlan
  obtain ⟨hadm, hcap⟩ := distance_engine p hp
  unfold Claims.moving_target_search.obligation_Coleman2024Linear_line_one_away_distance_1
  refine ⟨⟨lineStrategy 1 (fun w => p w.d) (fun w => speedBound w.u), hadm⟩,
    trivial, trivial, trivial, ?_, ?_⟩
  · let w : MTInstance := ⟨1, 2, 0, false, 1, 0⟩
    have hw : WellFormed axes_line_one_away_distance w := by
      norm_num [WellFormed, RobotsOk, DomainOk, DirectionOk, axes_line_one_away_distance, w]
    refine ⟨⟨w, hw⟩, rfl, ?_⟩
    change (0 : ℝ) ≤ 3 / 4 ∨ 3 / 4 < (0 : ℝ)
    norm_num
  · intro w _ _
    exact ⟨hcap w.1 w.2, le_rfl⟩

/-- Upper-bound row for the line, one robot, target one away, nothing known: the generated
obligation `Claims.moving_target_search.obligation_Coleman2024Linear_line_one_away_none_1`
holds for `model_line_one_away_none`, with the assumptions equality discharged by `rfl`.
The witness is `lineStrategy 1 (fun _ => p 1) (fun w => noneBound w.d w.u)`, a fixed-scale
trajectory from the source plan `p` given by `exists_sourcePlan`; admissibility and capture come
from `none_engine`. The domain is shown inhabited by the instance d=1, u=0 (`w`), and each
well-formed instance is captured within the stated bound `noneBound w.d w.u`. -/
theorem obligation_Coleman2024Linear_line_one_away_none_1 :
    Claims.moving_target_search.obligation_Coleman2024Linear_line_one_away_none_1
      model_line_one_away_none (by rfl) := by
  obtain ⟨p, hp⟩ := exists_sourcePlan
  obtain ⟨hadm, hcap⟩ := none_engine p hp
  unfold Claims.moving_target_search.obligation_Coleman2024Linear_line_one_away_none_1
  refine ⟨⟨lineStrategy 1 (fun _ => p 1) (fun w => noneBound w.d w.u), hadm⟩,
    trivial, trivial, trivial, ?_, ?_⟩
  · let w : MTInstance := ⟨1, 2, 0, false, 1, 0⟩
    have hw : WellFormed axes_line_one_away_none w := by
      norm_num [WellFormed, RobotsOk, DomainOk, DirectionOk, axes_line_one_away_none, w]
    refine ⟨⟨w, hw⟩, rfl, ?_⟩
    change (1 : ℝ) / (1 - 0) ≤ 4 ∨ 4 < (1 : ℝ) / (1 - 0)
    norm_num
  · intro w _ _
    exact ⟨hcap w.1 w.2, le_rfl⟩


end Rows
end MobilityMatters.Survey.MovingTargetSearch.ColemanAway

#print axioms MobilityMatters.Survey.MovingTargetSearch.ColemanAway.Rows.obligation_Coleman2024Linear_line_one_away_distance_1
#print axioms MobilityMatters.Survey.MovingTargetSearch.ColemanAway.Rows.obligation_Coleman2024Linear_line_one_away_none_1
