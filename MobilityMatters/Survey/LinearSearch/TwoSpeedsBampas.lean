module

public import MobilityMatters.Techniques.LineSearch.TwoSpeedsCowPath
public import MobilityMatters.Survey.LinearSearch.TwoSpeeds
public import MobilityMatters.Survey.Evacuation.Models.LineTwoSpeedsF2f
public import MobilityMatters.Formalization.Claims.Evacuation.LineTwoSpeedsF2f
public import MobilityMatters.Survey.Evacuation.Models.Assumptions.LineTwoSpeedsF2f

@[expose] public section

/-!
# Two robots of speeds `1` and `v`: the algorithm `A*` of [Bampas2019Speeds] (11 Nov 2026)

[Bampas2019Speeds] Section 3.1, Proposition 3.1 and Corollary 3.2: two robots, the fast one `R`
(speed `1`) and the slow one `r` (speed `v ≤ 1`), communicating by meeting, both must reach the
target; the competitive ratio is `sup v · t / |p|`.  With `a = min(v, 1/3)` and
`c = (1+a)/(2a) ≥ 2`, both robots visit the points `p_k = (-c)^k` in order, `R` at speed `1`
from time `0`, `r` at speed `a` after waiting `4` time units at the origin; they meet at `p_k`
when `r` arrives there for the first time and `R` for the second time.  When `R` finds the target
it runs to meet `r`, and then `r` walks to the target.  The ratio is `(1+3v)/(1-v)` for
`v ≤ 1/3` and `9v` for `v ≥ 1/3` (Theorem 3.11's upper half).

**The formal strategy.**  `R`'s walk is the cow path with excursions `j` from `E_j` to
`E_{j+1}` (`E_j = 2(c^j-1)/(c-1)`, `Excursions.gEnd`) to the depth `c^j` on the side `(-1)^j`
(`Y`, built on `Excursions.exIdx` and `Excursions.ePos`), so that `R` is at `p_k` at `E_k + c^k`;
`r` walks `Y` at speed `a` from time `4` (`Z t = Y(a (t - 4))`).  For the target `x`, `K` is the
first excursion on the side of `x` of depth `≥ |x|`; `R` finds `x` at `F = E_K + |x|`, goes to the
point `P = Z M` where `r` is at the meeting time `M` (three cases: `x = 1`, `x ∈ [-c, -1]`, and
`K ≥ 2`, where `M = t_k + 2δ/(1-a)`, `t_k = E_K + c^k` the second visit of `p_k`, `k = K - 2`,
`δ = |x| - c^k`), and `r` walks from `P` to `x` at speed `a`.  In every case `R` reaches `P`
exactly at `M` (`|P - x| = M - F`), and `r` reaches `x` by `(1+3a)/(a(1-a)) · |x|`.

The generated row reads the ratio from the strategy's `speedBound` at the instance's speeds
(the assembler's field since 11 Nov 2026), and the deadline of the task is that ratio times
`|x| / min(1, v)`.
-/

namespace MobilityMatters.Survey.LinearSearch.TwoSpeedsBampas

open MobilityMatters.Formalization
open MobilityMatters.Search
open MobilityMatters.Assemble.Search
open MobilityMatters.Assemble.Search.Compose
open MobilityMatters.Assemble.Search.Assumptions
open MobilityMatters.Survey.LinearSearch.Models
open MobilityMatters.Survey.EvacuationRows.LinePlan
open MobilityMatters.Techniques.Excursions (exIdx ePos exIdx_spec exIdx_eq ePos_le
  ePos_at ePos_lip ePos_leg ePos_nonneg gEnd gEnd_zero gEnd_succ gEnd_strictMono gEnd_nonneg
  gEnd_unbounded)

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The algorithm in the model of the linear-search variant. -/
noncomputable def bampasAlgo : Models.model_two_speeds.Algo :=
  ⟨bampas, bampas_admissible Models.parts_two_speeds rfl rfl rfl rfl
    (show Problems.RobotsTwo 2 from rfl) rfl Model.Algorithm.Deterministic.admitsCoinFree⟩

theorem bampas_solves (w : Models.model_two_speeds.World) :
    Models.model_two_speeds.Solves bampasAlgo w := by
  intro i _
  exact bampas_reaches Models.parts_two_speeds rfl rfl w.2 i

theorem bampas_cost (w : Models.model_two_speeds.World) :
    Models.model_two_speeds.cost bampasAlgo w = ratioOf (w.1.speeds 1) := by
  change bampas.dist.expect (fun _ => ratioOf (w.1.speeds 1)) = _
  exact SearchDistribution.expect_const _ _

/-- **[Bampas2019Speeds] Theorem 3.11, the upper half** — the generated row, exactly. -/
theorem obligation_Bampas2019Speeds_two_speeds_1 :
    Claims.linear_search.obligation_Bampas2019Speeds_two_speeds_1 Models.model_two_speeds rfl := by
  have hk : RobotsOk Models.parts_two_speeds 2 := (show Problems.RobotsTwo 2 from rfl)
  have hw : WellFormed Models.parts_two_speeds (instanceOf .line .one 2) :=
    wellFormed_instanceOf Models.parts_two_speeds .line .one 2 hk (by norm_num)
      (exitsOne_ok_instanceOf _ _ _) (line_ok_instanceOf _ _) (by first | trivial | exact ⟨fun _ => one_pos, fun _ => rfl⟩ | exact ⟨fun _ => one_pos, rfl, le_rfl, fun _ _ => rfl⟩) (by first | trivial | exact fun h => nomatch h)
  refine ⟨bampasAlgo, trivial, trivial, trivial, ⟨⟨instanceOf .line .one 2, hw⟩, rfl, ?_⟩,
    fun w _ _ => ⟨bampas_solves w, le_of_eq (bampas_cost w)⟩⟩
  show (instanceOf .line .one 2).speeds 1 > 0 ∧ (instanceOf .line .one 2).speeds 1 ≤ 1 ∧
    ((instanceOf .line .one 2).speeds 1 ≤ 1 / 3 ∨ (instanceOf .line .one 2).speeds 1 ≥ 1 / 3)
  have : (instanceOf .line .one 2).speeds 1 = 1 := rfl
  rw [this]
  norm_num

/-- **[Chrobak2015GroupSearch] Theorem 4** — the generated row, exactly (restated by hub task 279,
coordinator rulings of 23 and 25 Nov 2026): for slow speed `v ≥ 1/3` the time `9d` of the source
(PDF p. 11) is the ratio `9v` of the model, whose ratio is the time over `d/v`
([Bampas2019Speeds] p. 5).  `A*` meets it: its claimed ratio is `ratioOf v`, which is `9v` for
`v > 1/3` and `(1+3v)/(1-v) = 3 = 9v` at `v = 1/3` ([Bampas2019Speeds] Proposition 3.1,
p. 7: `t(A*, p) < 9|p|` for `1/3 ≤ v ≤ 1`).  At `v ≥ 1/3`, `A*` is Chrobak's own strategy
(`a = 1/3`, `c = 2`: doubling, the slow robot waits `4` and walks at `1/3`).  The former reading
(ratio `9`) is kept as `TwoSpeeds.mimicry_ratio_nine_two_speeds`. -/
theorem obligation_Chrobak2015GroupSearch_two_speeds_0 :
    Claims.linear_search.obligation_Chrobak2015GroupSearch_two_speeds_0
      Models.model_two_speeds rfl := by
  have hk : RobotsOk Models.parts_two_speeds 2 := (show Problems.RobotsTwo 2 from rfl)
  have hw : WellFormed Models.parts_two_speeds (instanceOf .line .one 2) :=
    wellFormed_instanceOf Models.parts_two_speeds .line .one 2 hk (by norm_num)
      (exitsOne_ok_instanceOf _ _ _) (line_ok_instanceOf _ _) (by first | trivial | exact ⟨fun _ => one_pos, fun _ => rfl⟩ | exact ⟨fun _ => one_pos, rfl, le_rfl, fun _ _ => rfl⟩) (by first | trivial | exact fun h => nomatch h)
  refine ⟨bampasAlgo, trivial, trivial, trivial, ⟨⟨instanceOf .line .one 2, hw⟩, rfl, ?_⟩, ?_⟩
  · show (instanceOf .line .one 2).speeds 1 ≥ 1 / 3
    have : (instanceOf .line .one 2).speeds 1 = 1 := rfl
    rw [this]
    norm_num
  · intro w _ hD
    refine ⟨bampas_solves w, ?_⟩
    have hv : (1 : ℝ) / 3 ≤ w.1.speeds 1 := hD
    show Models.model_two_speeds.cost bampasAlgo w ≤ (9 : ℝ) * w.1.speeds 1
    rw [bampas_cost w]
    unfold ratioOf
    split_ifs with h
    · have h3 : w.1.speeds 1 = 1 / 3 := le_antisymm h hv
      rw [h3]
      norm_num
    · exact le_rfl

/-- **The upper half of the tightness row** `obligation_optimal_time_two_speeds`: the same
proposition as the row of Theorem 3.11.  Its lower half (restated on 11 Nov 2026 as
[Bampas2019Speeds] Proposition 3.10, the row `obligation_lb_Bampas2019Speeds_two_speeds_0`) is not
proved here. -/
theorem optimal_time_two_speeds_upper_half :
    RClaimAt Models.model_two_speeds Bound.finite Bound.finite Bound.finite
      (fun w => (Models.model_two_speeds.realParam (.speedOf 1) w) > (0 : ℝ) ∧
        (Models.model_two_speeds.realParam (.speedOf 1) w) ≤ (1 : ℝ) ∧
        ((Models.model_two_speeds.realParam (.speedOf 1) w) ≤ ((1 : ℝ) / (3 : ℝ)) ∨
          (Models.model_two_speeds.realParam (.speedOf 1) w) ≥ ((1 : ℝ) / (3 : ℝ))))
      (fun w => if (Models.model_two_speeds.realParam (.speedOf 1) w) ≤ ((1 : ℝ) / (3 : ℝ))
        then (((1 : ℝ) + ((3 : ℝ) * (Models.model_two_speeds.realParam (.speedOf 1) w))) /
          ((1 : ℝ) - (Models.model_two_speeds.realParam (.speedOf 1) w)))
        else ((9 : ℝ) * (Models.model_two_speeds.realParam (.speedOf 1) w))) :=
  obligation_Bampas2019Speeds_two_speeds_1

#print axioms obligation_Bampas2019Speeds_two_speeds_1
#print axioms optimal_time_two_speeds_upper_half
#print axioms obligation_Chrobak2015GroupSearch_two_speeds_0

/-! ## 7. The same strategy in the evacuation variant `line-two-speeds-f2f` -/

/-- The algorithm in the model of the evacuation variant. -/
noncomputable def bampasEvacAlgo :
    MobilityMatters.Survey.Evacuation.Models.model_line_two_speeds_f2f.Algo :=
  ⟨bampas, bampas_admissible MobilityMatters.Survey.Evacuation.Models.parts_line_two_speeds_f2f
    rfl rfl rfl rfl (show Problems.RobotsTwo 2 from rfl) rfl
    Model.Algorithm.Deterministic.admitsCoinFree⟩

theorem bampas_evac_solves (w : MobilityMatters.Survey.Evacuation.Models.model_line_two_speeds_f2f.World) :
    MobilityMatters.Survey.Evacuation.Models.model_line_two_speeds_f2f.Solves bampasEvacAlgo w := by
  intro i _
  obtain ⟨t, ht0, ht, hpt⟩ := bampas_reaches
    MobilityMatters.Survey.Evacuation.Models.parts_line_two_speeds_f2f rfl rfl w.2 i
  refine ⟨t, ht0, ?_, w.1.hidden, (line_facts (P :=
    MobilityMatters.Survey.Evacuation.Models.parts_line_two_speeds_f2f) rfl w.2).2.2.2, hpt⟩
  show t ≤ ratioOf (w.1.speeds 1) * dist w.1.start w.1.hidden / min (w.1.speeds 0) (w.1.speeds 1)
  rw [mul_div_right_comm]
  exact ht

/-- **[Bampas2019Speeds] Theorem 3.11, the upper half, in the evacuation variant** — the
generated row (restored on 11 Nov 2026), exactly. -/
theorem obligation_Bampas2019Speeds_line_two_speeds_f2f_0 :
    Claims.evacuation.obligation_Bampas2019Speeds_line_two_speeds_f2f_0
      MobilityMatters.Survey.Evacuation.Models.model_line_two_speeds_f2f
      MobilityMatters.Survey.Evacuation.Models.model_line_two_speeds_f2f_assumptions := by
  have hk : RobotsOk MobilityMatters.Survey.Evacuation.Models.parts_line_two_speeds_f2f 2 :=
    (show Problems.RobotsTwo 2 from rfl)
  have hw := wellFormed_instanceOf MobilityMatters.Survey.Evacuation.Models.parts_line_two_speeds_f2f
    .line .one 2 hk (by norm_num) (exitsOne_ok_instanceOf _ _ _) (line_ok_instanceOf _ _) (by first | trivial | exact ⟨fun _ => one_pos, fun _ => rfl⟩ | exact ⟨fun _ => one_pos, rfl, le_rfl, fun _ _ => rfl⟩) (by first | trivial | exact fun h => nomatch h)
  refine ⟨bampasEvacAlgo, trivial, trivial, trivial, ⟨⟨_, hw⟩, rfl, ?_⟩,
    fun w _ _ => ⟨bampas_evac_solves w, le_of_eq ?_⟩⟩
  · have h1 : MobilityMatters.Survey.Evacuation.Models.model_line_two_speeds_f2f.realParam
        (.speedOf 1) ⟨_, hw⟩ = 1 := rfl
    beta_reduce
    rw [h1]
    norm_num
  · change bampas.dist.expect (fun _ => ratioOf (w.1.speeds 1)) = _
    exact SearchDistribution.expect_const _ _

#print axioms obligation_Bampas2019Speeds_line_two_speeds_f2f_0

end MobilityMatters.Survey.LinearSearch.TwoSpeedsBampas
