module

public import MobilityMatters.Techniques.LineSearch.TwoSpeedsRuns
public import MobilityMatters.Survey.LinearSearch.TwoSpeedsLower

@[expose] public section

/-!
# Two robots of speeds `1` and `v`: the lower-bound and optimality rows (11 Nov 2026)

[Bampas2019Speeds] Proposition 3.10 and Theorem 3.11, as generated: for every slow speed
`0 < v ≤ 1`, every face-to-face solver claims at least `(1+3v)/(1−v)` (`v ≤ 1/3`) or `9v`
(`v ≥ 1/3`) at every instance of slow speed `v`.  The part `v ≥ 1/3` is `TwoSpeedsLower`
(the deb lane's `LineRuns.nine_le`); the part `v ≤ 1/3` is `TwoSpeedsChain.SRuns.tau_le`, the
finite form of Lemmas 3.3–3.9, applied to the runs of the solver on the line instances of the
speeds of the instance.  With the algorithm `A*` (`TwoSpeedsBampas`) this gives the two `lb_`
rows (with a solver in the same model) and the two optimality rows.
-/

namespace MobilityMatters.Survey.LinearSearch.TwoSpeedsLowerRows

open MobilityMatters.Search
open MobilityMatters.Assemble.Search
open MobilityMatters.Assemble.Search.Compose
open MobilityMatters.Assemble.Search.Assumptions
open MobilityMatters.Formalization
open MobilityMatters.Survey.EvacuationRows.Cone
open MobilityMatters.Survey.LinearSearch.TwoSpeedsLower
open MobilityMatters.Survey.LinearSearch.TwoSpeedsChain
open MobilityMatters.Survey.LinearSearch.TwoSpeedsChain.BRuns (tauS)
open MobilityMatters.Survey.Evacuation

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- **Linear search: every solver claims at least the bound at every instance.** -/
theorem bound_ls (A : Models.model_two_speeds.Algo)
    (hsol : ∀ w, Models.model_two_speeds.admits A w → Models.model_two_speeds.Solves A w)
    (w₀ : Models.model_two_speeds.World) :
    fb (w₀.1.speeds 1) ≤ Models.model_two_speeds.cost A w₀ := by
  have hsp := Compose.WellFormed.speedProfile w₀.2
  obtain ⟨h0, hv0, hv1⟩ := profile_facts (P := Models.parts_two_speeds) rfl rfl hsp
  unfold fb
  split_ifs with hv
  · have hk : A.1.k = 2 := by
      exact A.2.1
    have hmin : min (w₀.1.speeds 0) (w₀.1.speeds 1) = w₀.1.speeds 1 := by
      rw [h0]; exact min_eq_right hv1
    have hcost : Models.model_two_speeds.cost A w₀ = A.1.speedBound w₀.1.speeds := by
      change A.1.dist.expect (fun _ => A.1.speedBound w₀.1.speeds) = _
      exact SearchDistribution.expect_const _ _
    let R := ofStrat Models.parts_two_speeds rfl rfl rfl (fun _ => by first | trivial | exact fun h => nomatch h) (fun k (hk : Problems.RobotsTwo k) => by rw [show k = 2 from hk]; norm_num) rfl rfl rfl rfl A.1 A.2 hk
      w₀.1.speeds hsp (A.1.speedBound w₀.1.speeds / w₀.1.speeds 1) (fun x hx i => by
        have hw := lineInstSp_wf Models.parts_two_speeds rfl rfl rfl (fun _ => by first | trivial | exact fun h => nomatch h) (fun k (hk : Problems.RobotsTwo k) => by rw [show k = 2 from hk]; norm_num) A.1.k A.2.1
          w₀.1.speeds hsp x hx
        obtain ⟨t, ht0, htT, ht⟩ := hsol ⟨lineInstSp A.1.k w₀.1.speeds x, hw⟩ rfl i
          (by simp [lineInstSp, instanceOf])
        refine ⟨t, ht0, ?_, ht⟩
        have e : t ≤ (A.1.speedBound w₀.1.speeds / min (w₀.1.speeds 0) (w₀.1.speeds 1)) *
            dist (lineInstSp A.1.k w₀.1.speeds x).start
              (lineInstSp A.1.k w₀.1.speeds x).hidden := htT
        rwa [hmin, lineInstSp_dist] at e)
    have h := R.tau_le hv
    rw [hcost]
    exact of_tau hv0 h
  · exact nine_v_le_ls A hsol w₀

/-- **Evacuation: every face-to-face solver claims at least the bound at every instance.** -/
theorem bound_ev (A : Models.model_line_two_speeds_f2f.Algo)
    (hsol : ∀ w, Models.model_line_two_speeds_f2f.admits A w →
      Models.model_line_two_speeds_f2f.Solves A w)
    (w₀ : Models.model_line_two_speeds_f2f.World) :
    fb (w₀.1.speeds 1) ≤ Models.model_line_two_speeds_f2f.cost A w₀ := by
  have hsp := Compose.WellFormed.speedProfile w₀.2
  obtain ⟨h0, hv0, hv1⟩ := profile_facts (P := Models.parts_line_two_speeds_f2f) rfl rfl hsp
  unfold fb
  split_ifs with hv
  · have hk : A.1.k = 2 := by
      exact A.2.1
    have hmin : min (w₀.1.speeds 0) (w₀.1.speeds 1) = w₀.1.speeds 1 := by
      rw [h0]; exact min_eq_right hv1
    have hcost : Models.model_line_two_speeds_f2f.cost A w₀ = A.1.speedBound w₀.1.speeds := by
      change A.1.dist.expect (fun _ => A.1.speedBound w₀.1.speeds) = _
      exact SearchDistribution.expect_const _ _
    let R := ofStrat Models.parts_line_two_speeds_f2f rfl rfl rfl (fun _ => by first | trivial | exact fun h => nomatch h) (fun k (hk : Problems.RobotsTwo k) => by rw [show k = 2 from hk]; norm_num) rfl rfl rfl rfl A.1
      A.2 hk w₀.1.speeds hsp (A.1.speedBound w₀.1.speeds / w₀.1.speeds 1) (fun x hx i => by
        have hw := lineInstSp_wf Models.parts_line_two_speeds_f2f rfl rfl rfl (fun _ => by first | trivial | exact fun h => nomatch h) (fun k (hk : Problems.RobotsTwo k) => by rw [show k = 2 from hk]; norm_num) A.1.k
          A.2.1 w₀.1.speeds hsp x hx
        obtain ⟨t, ht0, htT, e, he, ht⟩ := hsol ⟨lineInstSp A.1.k w₀.1.speeds x, hw⟩ rfl i
          (by simp [lineInstSp, instanceOf])
        have he' : e = !₂[x, 0] := Finset.mem_singleton.mp he
        refine ⟨t, ht0, ?_, ht.trans he'⟩
        have e1 : t ≤ A.1.speedBound w₀.1.speeds *
            dist (lineInstSp A.1.k w₀.1.speeds x).start
              (lineInstSp A.1.k w₀.1.speeds x).hidden /
            min (w₀.1.speeds 0) (w₀.1.speeds 1) := htT
        rwa [hmin, lineInstSp_dist, mul_div_right_comm] at e1)
    have h := R.tau_le hv
    rw [hcost]
    exact of_tau hv0 h
  · exact nine_v_le_ev A hsol w₀

/-! ## The rows -/

/-- **Row `lb_Bampas2019Speeds_two_speeds_0`** ([Bampas2019Speeds] Proposition 3.10), exactly as
generated: attained at the instance itself. -/
theorem lb_two_speeds :
    Claims.linear_search.obligation_lb_Bampas2019Speeds_two_speeds_0
      Models.model_two_speeds rfl := by
  intro alg hsol w₀ hw₀ _ ε hε
  refine ⟨w₀, hw₀, rfl, ?_⟩
  have := bound_ls alg hsol w₀
  unfold fb at this
  show (if w₀.1.speeds 1 ≤ (1 : ℝ) / (3 : ℝ) then
      ((1 : ℝ) + ((3 : ℝ) * w₀.1.speeds 1)) / ((1 : ℝ) - w₀.1.speeds 1)
    else (9 : ℝ) * w₀.1.speeds 1) - ε ≤ _
  linarith

/-- The row with a solver in the same model (`A*`). -/
theorem obligation_lb_Bampas2019Speeds_two_speeds_0_nonvacuous :
    Claims.linear_search.obligation_lb_Bampas2019Speeds_two_speeds_0
        Models.model_two_speeds rfl ∧
      ∃ u : Models.model_two_speeds.Algo, ∀ w, Models.model_two_speeds.admits u w →
        Models.model_two_speeds.Solves u w :=
  ⟨lb_two_speeds, TwoSpeedsBampas.bampasAlgo, fun w _ => TwoSpeedsBampas.bampas_solves w⟩

/-- **Row `optimal_time_two_speeds`** — `A*` and the lower bound. -/
theorem obligation_optimal_time_two_speeds :
    Claims.linear_search.obligation_optimal_time_two_speeds Models.model_two_speeds rfl :=
  ⟨TwoSpeedsBampas.obligation_Bampas2019Speeds_two_speeds_1, lb_two_speeds⟩

/-- **Row `lb_Bampas2019Speeds_line_two_speeds_f2f_0`**, exactly as generated. -/
theorem lb_line_two_speeds_f2f :
    Claims.evacuation.obligation_lb_Bampas2019Speeds_line_two_speeds_f2f_0
      Models.model_line_two_speeds_f2f Models.model_line_two_speeds_f2f_assumptions := by
  intro alg hsol w₀ hw₀ _ ε hε
  refine ⟨w₀, hw₀, rfl, ?_⟩
  have := bound_ev alg hsol w₀
  unfold fb at this
  show (if w₀.1.speeds 1 ≤ (1 : ℝ) / (3 : ℝ) then
      ((1 : ℝ) + ((3 : ℝ) * w₀.1.speeds 1)) / ((1 : ℝ) - w₀.1.speeds 1)
    else (9 : ℝ) * w₀.1.speeds 1) - ε ≤ _
  linarith

/-- The row with a solver in the same model (`A*`). -/
theorem obligation_lb_Bampas2019Speeds_line_two_speeds_f2f_0_nonvacuous :
    Claims.evacuation.obligation_lb_Bampas2019Speeds_line_two_speeds_f2f_0
        Models.model_line_two_speeds_f2f Models.model_line_two_speeds_f2f_assumptions ∧
      ∃ u : Models.model_line_two_speeds_f2f.Algo, ∀ w,
        Models.model_line_two_speeds_f2f.admits u w → Models.model_line_two_speeds_f2f.Solves u w :=
  ⟨lb_line_two_speeds_f2f, TwoSpeedsBampas.bampasEvacAlgo,
    fun w _ => TwoSpeedsBampas.bampas_evac_solves w⟩

/-- **Row `optimal_time_line_two_speeds_f2f`** — `A*` and the lower bound. -/
theorem obligation_optimal_time_line_two_speeds_f2f :
    Claims.evacuation.obligation_optimal_time_line_two_speeds_f2f
      Models.model_line_two_speeds_f2f Models.model_line_two_speeds_f2f_assumptions :=
  ⟨TwoSpeedsBampas.obligation_Bampas2019Speeds_line_two_speeds_f2f_0, lb_line_two_speeds_f2f⟩

#print axioms obligation_lb_Bampas2019Speeds_two_speeds_0_nonvacuous
#print axioms obligation_optimal_time_two_speeds
#print axioms obligation_lb_Bampas2019Speeds_line_two_speeds_f2f_0_nonvacuous
#print axioms obligation_optimal_time_line_two_speeds_f2f

end MobilityMatters.Survey.LinearSearch.TwoSpeedsLowerRows
