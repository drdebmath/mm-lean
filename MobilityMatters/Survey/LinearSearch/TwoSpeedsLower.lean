module

public import MobilityMatters.Techniques.LineSearch.TwoSpeedsRuns
public import MobilityMatters.Survey.LinearSearch.TwoSpeedsBampas

@[expose] public section

/-!
# Two robots of speeds `1` and `v`: the lower bound `9v` (11 Nov 2026)

[Bampas2019Speeds] §3.2: every algorithm with communication by meeting has `τ(A) ≥ τ(A*)`.  Its
part for `v ≥ 1/3`, `CR ≥ 9v`, is the face-to-face bound `τ ≥ 9` of Lemma 3.3 / Corollary 3.4,
which holds for any number of robots of speed at most `1`: the deb lane's finite form of it is
`EvacuationRows.LineF2FLower.LineRuns.nine_le`.  Here it is ported to the two two-speed models
(linear search `two-speeds`, evacuation `line-two-speeds-f2f`): for a fixed speed vector `sp`
(the slow speed `v = sp 1`), the runs of a solver on the line instances with the speeds `sp` are
`LineRuns` with the ratio `speedBound sp / v` (the deadline of the task), so
`9 v ≤ speedBound sp`, which is the cost of the solver on every instance of speeds `sp`.

For `v ≥ 1/3` this is the survey's bound; for `v < 1/3` the bound `(1+3v)/(1-v)` is larger than
`9v` and needs the source's Lemmas 3.3–3.9 (not done): the three `lb_` rows are one statement over
all `v`, so they stay STATED ONLY, and the theorems below record the part for `v ≥ 1/3`.
-/

namespace MobilityMatters.Survey.LinearSearch.TwoSpeedsLower

open MobilityMatters.Formalization
open MobilityMatters.Search
open MobilityMatters.Assemble.Search
open MobilityMatters.Assemble.Search.Compose
open MobilityMatters.Assemble.Search.Assumptions
open MobilityMatters.Survey.Evacuation
open MobilityMatters.Survey.EvacuationRows.Cone
open MobilityMatters.Survey.EvacuationRows.LineF2FLower (LineRuns dist_on_line)

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-! ## The two models -/

/-- **Linear search, two speeds: every solver's ratio at the speeds `sp` is at least `9 v`.** -/
theorem nine_v_le_ls (A : Models.model_two_speeds.Algo)
    (hsol : ∀ w, Models.model_two_speeds.admits A w → Models.model_two_speeds.Solves A w)
    (w₀ : Models.model_two_speeds.World) :
    9 * w₀.1.speeds 1 ≤ Models.model_two_speeds.cost A w₀ := by
  have hsp := Compose.WellFormed.speedProfile w₀.2
  obtain ⟨h0, hv0, hv1⟩ := speeds_eq (P := Models.parts_two_speeds) rfl rfl w₀.2
  have hmin : min (w₀.1.speeds 0) (w₀.1.speeds 1) = w₀.1.speeds 1 := by
    rw [h0]; exact min_eq_right hv1
  have hcost : Models.model_two_speeds.cost A w₀ = A.1.speedBound w₀.1.speeds := by
    change A.1.dist.expect (fun _ => A.1.speedBound w₀.1.speeds) = _
    exact SearchDistribution.expect_const _ _
  let R := runsSp Models.parts_two_speeds rfl rfl rfl (fun _ => by first | trivial | exact fun h => nomatch h) (fun k (hk : Problems.RobotsTwo k) => by rw [show k = 2 from hk]; norm_num) rfl rfl rfl rfl A.1 A.2
    w₀.1.speeds hsp (A.1.speedBound w₀.1.speeds / w₀.1.speeds 1) (fun x hx i => by
      have hw := lineInstSp_wf Models.parts_two_speeds rfl rfl rfl (fun _ => by first | trivial | exact fun h => nomatch h) (fun k (hk : Problems.RobotsTwo k) => by rw [show k = 2 from hk]; norm_num) A.1.k A.2.1
        w₀.1.speeds hsp x hx
      obtain ⟨t, ht0, htT, ht⟩ := hsol ⟨lineInstSp A.1.k w₀.1.speeds x, hw⟩ rfl i
        (by simp [lineInstSp, instanceOf])
      refine ⟨t, ht0, ?_, ht⟩
      have e : t ≤ (A.1.speedBound w₀.1.speeds / min (w₀.1.speeds 0) (w₀.1.speeds 1)) *
          dist (lineInstSp A.1.k w₀.1.speeds x).start (lineInstSp A.1.k w₀.1.speeds x).hidden :=
        htT
      rwa [hmin, lineInstSp_dist] at e)
  have hk : 0 < A.1.k := by have h : A.1.k = 2 := A.2.1; omega
  have h9 : 9 ≤ A.1.speedBound w₀.1.speeds / w₀.1.speeds 1 := R.nine_le hk
  rw [hcost]
  rw [le_div_iff₀ hv0] at h9
  linarith

/-- **Evacuation, two speeds face-to-face: every solver's ratio at the speeds `sp` is at least
`9 v`.** -/
theorem nine_v_le_ev (A : Models.model_line_two_speeds_f2f.Algo)
    (hsol : ∀ w, Models.model_line_two_speeds_f2f.admits A w →
      Models.model_line_two_speeds_f2f.Solves A w)
    (w₀ : Models.model_line_two_speeds_f2f.World) :
    9 * w₀.1.speeds 1 ≤ Models.model_line_two_speeds_f2f.cost A w₀ := by
  have hsp := Compose.WellFormed.speedProfile w₀.2
  obtain ⟨h0, hv0, hv1⟩ := speeds_eq (P := Models.parts_line_two_speeds_f2f) rfl rfl w₀.2
  have hmin : min (w₀.1.speeds 0) (w₀.1.speeds 1) = w₀.1.speeds 1 := by
    rw [h0]; exact min_eq_right hv1
  have hcost : Models.model_line_two_speeds_f2f.cost A w₀ = A.1.speedBound w₀.1.speeds := by
    change A.1.dist.expect (fun _ => A.1.speedBound w₀.1.speeds) = _
    exact SearchDistribution.expect_const _ _
  let R := runsSp Models.parts_line_two_speeds_f2f rfl rfl rfl (fun _ => by first | trivial | exact fun h => nomatch h) (fun k (hk : Problems.RobotsTwo k) => by rw [show k = 2 from hk]; norm_num) rfl rfl rfl rfl A.1 A.2
    w₀.1.speeds hsp (A.1.speedBound w₀.1.speeds / w₀.1.speeds 1) (fun x hx i => by
      have hw := lineInstSp_wf Models.parts_line_two_speeds_f2f rfl rfl rfl (fun _ => by first | trivial | exact fun h => nomatch h) (fun k (hk : Problems.RobotsTwo k) => by rw [show k = 2 from hk]; norm_num) A.1.k
        A.2.1 w₀.1.speeds hsp x hx
      obtain ⟨t, ht0, htT, e, he, ht⟩ := hsol ⟨lineInstSp A.1.k w₀.1.speeds x, hw⟩ rfl i
        (by simp [lineInstSp, instanceOf])
      have he' : e = !₂[x, 0] := Finset.mem_singleton.mp he
      refine ⟨t, ht0, ?_, ht.trans he'⟩
      have e1 : t ≤ A.1.speedBound w₀.1.speeds *
          dist (lineInstSp A.1.k w₀.1.speeds x).start (lineInstSp A.1.k w₀.1.speeds x).hidden /
          min (w₀.1.speeds 0) (w₀.1.speeds 1) := htT
      rwa [hmin, lineInstSp_dist, mul_div_right_comm] at e1)
  have hk : 0 < A.1.k := by have h : A.1.k = 2 := A.2.1; omega
  have h9 : 9 ≤ A.1.speedBound w₀.1.speeds / w₀.1.speeds 1 := R.nine_le hk
  rw [hcost]
  rw [le_div_iff₀ hv0] at h9
  linarith

/-- The survey's bound is `9v` from `v = 1/3` on. -/
theorem bound_eq_nine_v {v : ℝ} (hv : 1 / 3 ≤ v) :
    (if v ≤ (1 : ℝ) / (3 : ℝ) then ((1 : ℝ) + (3 : ℝ) * v) / ((1 : ℝ) - v) else (9 : ℝ) * v) =
      9 * v := by
  split_ifs with h
  · have : v = 1 / 3 := le_antisymm h hv
    subst this; norm_num
  · rfl

/-- **The row `lb_Bampas2019Speeds_two_speeds_0` for `v ≥ 1/3`** (the generated statement with its
domain restricted to `v ≥ 1/3`; the row itself is over all `v` and stays STATED ONLY). -/
theorem lb_two_speeds_ge_third (alg : Models.model_two_speeds.Algo)
    (hsol : ∀ w, Models.model_two_speeds.admits alg w → Models.model_two_speeds.Solves alg w)
    (w₀ : Models.model_two_speeds.World)
    (hv : 1 / 3 ≤ Models.model_two_speeds.realParam (.speedOf 1) w₀) (ε : ℝ) (hε : 0 < ε) :
    ∃ w : Models.model_two_speeds.World, Models.model_two_speeds.admits alg w ∧
      Models.model_two_speeds.realParam (.speedOf 1) w =
        Models.model_two_speeds.realParam (.speedOf 1) w₀ ∧
      (if Models.model_two_speeds.realParam (.speedOf 1) w₀ ≤ (1 : ℝ) / (3 : ℝ) then
          ((1 : ℝ) + (3 : ℝ) * Models.model_two_speeds.realParam (.speedOf 1) w₀) /
            ((1 : ℝ) - Models.model_two_speeds.realParam (.speedOf 1) w₀)
        else (9 : ℝ) * Models.model_two_speeds.realParam (.speedOf 1) w₀) - ε ≤
        Models.model_two_speeds.cost alg w := by
  refine ⟨⟨lineInstSp alg.1.k w₀.1.speeds 1, lineInstSp_wf Models.parts_two_speeds rfl rfl rfl
    (fun _ => by first | trivial | exact fun h => nomatch h) (fun k (hk : Problems.RobotsTwo k) => by rw [show k = 2 from hk]; norm_num) alg.1.k alg.2.1 w₀.1.speeds (Compose.WellFormed.speedProfile w₀.2) 1 (by norm_num)⟩, rfl, rfl, ?_⟩
  rw [bound_eq_nine_v hv]
  have := nine_v_le_ls alg hsol ⟨lineInstSp alg.1.k w₀.1.speeds 1, lineInstSp_wf
    Models.parts_two_speeds rfl rfl rfl (fun _ => by first | trivial | exact fun h => nomatch h) (fun k (hk : Problems.RobotsTwo k) => by rw [show k = 2 from hk]; norm_num) alg.1.k alg.2.1 w₀.1.speeds
    (Compose.WellFormed.speedProfile w₀.2) 1 (by norm_num)⟩
  change 9 * w₀.1.speeds 1 - ε ≤ _
  change 9 * w₀.1.speeds 1 ≤ _ at this
  linarith

/-- **The row `lb_Bampas2019Speeds_line_two_speeds_f2f_0` for `v ≥ 1/3`** (same reading). -/
theorem lb_line_two_speeds_f2f_ge_third (alg : Models.model_line_two_speeds_f2f.Algo)
    (hsol : ∀ w, Models.model_line_two_speeds_f2f.admits alg w →
      Models.model_line_two_speeds_f2f.Solves alg w)
    (w₀ : Models.model_line_two_speeds_f2f.World)
    (hv : 1 / 3 ≤ Models.model_line_two_speeds_f2f.realParam (.speedOf 1) w₀) (ε : ℝ)
    (hε : 0 < ε) :
    ∃ w : Models.model_line_two_speeds_f2f.World, Models.model_line_two_speeds_f2f.admits alg w ∧
      Models.model_line_two_speeds_f2f.realParam (.speedOf 1) w =
        Models.model_line_two_speeds_f2f.realParam (.speedOf 1) w₀ ∧
      (if Models.model_line_two_speeds_f2f.realParam (.speedOf 1) w₀ ≤ (1 : ℝ) / (3 : ℝ) then
          ((1 : ℝ) + (3 : ℝ) * Models.model_line_two_speeds_f2f.realParam (.speedOf 1) w₀) /
            ((1 : ℝ) - Models.model_line_two_speeds_f2f.realParam (.speedOf 1) w₀)
        else (9 : ℝ) * Models.model_line_two_speeds_f2f.realParam (.speedOf 1) w₀) - ε ≤
        Models.model_line_two_speeds_f2f.cost alg w := by
  refine ⟨⟨lineInstSp alg.1.k w₀.1.speeds 1, lineInstSp_wf Models.parts_line_two_speeds_f2f rfl
    rfl rfl (fun _ => by first | trivial | exact fun h => nomatch h) (fun k (hk : Problems.RobotsTwo k) => by rw [show k = 2 from hk]; norm_num) alg.1.k alg.2.1 w₀.1.speeds (Compose.WellFormed.speedProfile w₀.2) 1 (by norm_num)⟩, rfl, rfl,
    ?_⟩
  rw [bound_eq_nine_v hv]
  have := nine_v_le_ev alg hsol ⟨lineInstSp alg.1.k w₀.1.speeds 1, lineInstSp_wf
    Models.parts_line_two_speeds_f2f rfl rfl rfl (fun _ => by first | trivial | exact fun h => nomatch h) (fun k (hk : Problems.RobotsTwo k) => by rw [show k = 2 from hk]; norm_num) alg.1.k alg.2.1 w₀.1.speeds
    (Compose.WellFormed.speedProfile w₀.2) 1 (by norm_num)⟩
  change 9 * w₀.1.speeds 1 - ε ≤ _
  change 9 * w₀.1.speeds 1 ≤ _ at this
  linarith

#print axioms lb_two_speeds_ge_third
#print axioms lb_line_two_speeds_f2f_ge_third

end MobilityMatters.Survey.LinearSearch.TwoSpeedsLower
