module

public import MobilityMatters.Survey.LinearSearch.TwoSpeedsBampas
public import MobilityMatters.Survey.Evacuation.Models.LineTwoSpeedsWireless
public import MobilityMatters.Formalization.Claims.Evacuation.LineTwoSpeedsWireless
public import MobilityMatters.Survey.Evacuation.Models.Assumptions.LineTwoSpeedsWireless

@[expose] public section

/-!
# Two wireless robots of speeds `1` and `v`: `A*` or `B*` (11 Nov 2026)

[Bampas2019Speeds] Section 4.1 and Theorem 4.8: with wireless communication, the algorithm `B*`
— the fast robot `R` walks right at the reduced speed `v' = (√(v²+8v) − v)/2`, the slow robot
`r` walks left at `v`; the finder tells the other one at once, which runs to the target at its
full speed — has the ratio `(2 + v + √(v²+8v))/2`, and `A*` (Section 3.1, still admissible with
wireless communication) has `(1+3v)/(1−v)`; the better one is `A*` for `v ≤ √17 − 4` and `B*`
above.  The strategy below reads `v` from the instance (its shape) and runs the better one.

* `B*`: if `x ≥ 0`, `R` finds it at `x/v'`, and `r`, then at `−v x/v'`, reaches it at
  `2x/v' + x/v`; if `x < 0`, `r` finds it at `|x|/v`, and `R`, then at `v'|x|/v`, reaches it at
  `|x|/v + v'|x|/v + |x|`, the same multiple of `|x|` because `v'² + v v' = 2v`.  So both robots
  are at the target by `(2/v' + 1/v)|x| = (2 + v + √(v²+8v))/(2v) · |x|`.
-/

namespace MobilityMatters.Survey.LinearSearch.TwoSpeedsWireless

open MobilityMatters.Formalization
open MobilityMatters.Search
open MobilityMatters.Assemble.Search
open MobilityMatters.Assemble.Search.Compose
open MobilityMatters.Assemble.Search.Assumptions
open MobilityMatters.Survey.EvacuationRows.LinePlan
open MobilityMatters.Survey.LinearSearch.TwoSpeedsBampas

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-! ## 1. A strategy on the line that reads the slow speed -/

/-- The strategy whose robot `i` is at `(pos v x i t, 0)`, `v` the slow speed of the instance and
`x` its target, claiming the ratio `sb v`. -/
noncomputable def speedPlan (pos : ℝ → ℝ → Fin 2 → ℝ → ℝ) (sb : ℝ → ℝ) : SearchStrategy where
  k := 2
  speed := fun _ => 1
  senders := ∅
  coins := fun _ => 0
  γ := fun w _ i t => !₂[pos (w.speeds 1) (w.hidden 0) i t, 0]
  T := 9
  speedBound := fun sp => sb (sp 1)
  reports := fun w i t =>
    if (!₂[pos (w.speeds 1) (w.hidden 0) i t, 0] : E) = w.hidden then some w.hidden else none

/-- **A speed plan is admissible**, from the scalar facts on every slow speed `0 < v ≤ 1` and
every target `|x| ≥ 1`: the origin, the speeds (`1` and `v`), and a witness of every divergence
from the reference motion `ref` — a robot that was at the target at a time `F ≤ s` and from which
the diverging robot could learn it, in the communication model `c` of the parts.  (Stated over the
parts of the composed engine since task 90, 16 Nov 2026; checked equivalent to the reference
statement in `Assemble/Search/RestateCheckCleanup.lean`.) -/
theorem speedPlan_admissible (pos : ℝ → ℝ → Fin 2 → ℝ → ℝ) (sb : ℝ → ℝ)
    (P : Parts) (c : Communication) (hline : P.domain = Family.Domain.Line.meaning)
    (hsp : P.speeds = Model.Speeds.Distinct.meaning) (hfaults : P.faults = Model.Faults.None.meaning)
    (hc : (c = .f2f ∧ P.communication = Model.Communication.F2f.meaning) ∨
      (c = .sr ∧ P.communication = Model.Communication.Sr.meaning) ∨
      (c = .wireless ∧ P.communication = Model.Communication.Wireless.meaning))
    (hrob : P.robots.ok 2)
    (ref : ℝ → Fin 2 → ℝ → ℝ)
    (horigin : ∀ v x, 0 < v → v ≤ 1 → 1 ≤ |x| → ∀ i, pos v x i 0 = 0)
    (hlip0 : ∀ v x, 0 < v → v ≤ 1 → 1 ≤ |x| → Lip1 (pos v x 0))
    (hlip1 : ∀ v x, 0 < v → v ≤ 1 → 1 ≤ |x| → ∀ s t, 0 ≤ s → s ≤ t →
      |pos v x 1 t - pos v x 1 s| ≤ v * (t - s))
    (hdiv : ∀ v x, 0 < v → v ≤ 1 → 1 ≤ |x| → ∀ (i : Fin 2) (s : ℝ),
      pos v x i s ≠ ref v i s → ∃ (j : Fin 2) (F : ℝ), 0 ≤ F ∧ F ≤ s ∧ pos v x j F = x ∧
        Learns c (∅ : Set (Fin 2)) (fun i t => (!₂[pos v x i t, 0] : E))
          j i F s)
    (hstart : P.goal.startOk = Goal.commonStart) (hcoins : P.algorithm.AdmitsCoinFree) :
    Admissible P (speedPlan pos sb) := by
  have facts : ∀ w, WellFormed P w → w.speeds 0 = 1 ∧ 0 < w.speeds 1 ∧ w.speeds 1 ≤ 1 ∧
      1 ≤ |w.hidden 0| := by
    intro w hw
    obtain ⟨h0, hv0, hv1⟩ := speeds_of hline hsp hw
    exact ⟨h0, hv0, hv1, (line_facts hline hw).1⟩
  refine ⟨hrob, ?_, ?_, ?_, ?_, ?_, hcoins _ (fun _ _ _ _ _ => rfl), ?_⟩
  · intro w hw
    rw [hstart]
    intro r i
    obtain ⟨-, hv0, hv1, hx⟩ := facts w hw
    have hd := domainOk_line hline hw
    rw [hd.2.2.2.1]
    change (!₂[pos (w.speeds 1) (w.hidden 0) i 0, 0] : E) = 0
    rw [horigin _ _ hv0 hv1 hx i]
    exact zero_eq_linePoint.symm
  · intro w hw
    obtain ⟨h0, hv0, hv1, hx⟩ := facts w hw
    rw [hsp]
    refine ⟨fun i => ?_, fun i s t hs hst => ?_⟩
    · rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with h | h <;> subst h
      · show 0 < w.speeds 0; rw [h0]; norm_num
      · exact hv0
    · change dist (!₂[pos (w.speeds 1) (w.hidden 0) i s, 0] : E)
        !₂[pos (w.speeds 1) (w.hidden 0) i t, 0] ≤ w.speeds i.val * (t - s)
      rw [dist_line, abs_sub_comm]
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with h | h <;> subst h
      · show |pos _ _ 0 t - pos _ _ 0 s| ≤ w.speeds 0 * (t - s)
        rw [h0, one_mul]
        exact hlip0 _ _ hv0 hv1 hx s t hs hst
      · exact hlip1 _ _ hv0 hv1 hx s t hs hst
  · intro w hw r i t _
    have hd := domainOk_line hline hw
    rw [hd.2.2.1]
    change (!₂[pos (w.speeds 1) (w.hidden 0) i t, 0] : E) 1 = 0
    rfl
  · intro w w' hw hw'
    refine commOk_parts hfaults hc ?_
    intro hshape r i s hne
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hsp'⟩ := hshape
    have found : ∀ u, WellFormed P u → ∀ (j : Fin 2) (F : ℝ), 0 ≤ F →
        pos (u.speeds 1) (u.hidden 0) j F = u.hidden 0 → Found (speedPlan pos sb) u j F := by
      intro u hu j F hF hp
      refine ⟨F, hF, le_rfl, ?_⟩
      change (!₂[pos (u.speeds 1) (u.hidden 0) j F, 0] : E) = u.hidden
      rw [hp]
      exact (line_facts hline hu).2.2.1
    by_cases h1 : pos (w.speeds 1) (w.hidden 0) i s = ref (w.speeds 1) i s
    · by_cases h2 : pos (w'.speeds 1) (w'.hidden 0) i s = ref (w'.speeds 1) i s
      · exfalso
        apply hne
        change (!₂[pos (w.speeds 1) (w.hidden 0) i s, 0] : E) =
          !₂[pos (w'.speeds 1) (w'.hidden 0) i s, 0]
        rw [h1, h2, hsp']
      · obtain ⟨-, hv0, hv1, hx⟩ := facts w' hw'
        obtain ⟨j, F, hF0, hFs, hp, hl⟩ := hdiv _ _ hv0 hv1 hx i s h2
        exact ⟨j, F, hF0, hFs, Or.inr ⟨hl, found w' hw' j F hF0 hp⟩⟩
    · obtain ⟨-, hv0, hv1, hx⟩ := facts w hw
      obtain ⟨j, F, hF0, hFs, hp, hl⟩ := hdiv _ _ hv0 hv1 hx i s h1
      exact ⟨j, F, hF0, hFs, Or.inl ⟨hl, found w hw j F hF0 hp⟩⟩
  · intro w _
    rw [hfaults]
    change NoFaults (fun i t => (!₂[pos (w.speeds 1) (w.hidden 0) i t, 0] : E))
      w.hidden ((speedPlan pos sb).reports w)
    intro i
    exact reports_reliable
      (γ := fun i t => (!₂[pos (w.speeds 1) (w.hidden 0) i t, 0] : E)) (fun _ _ => rfl) i
  · rw [hsp]
    intro h
    cases h

/-! ## 2. `B*` -/

/-- The reduced speed of the fast robot, `v' = (√(v²+8v) − v)/2`. -/
noncomputable def vp (v : ℝ) : ℝ := (Real.sqrt (v ^ 2 + 8 * v) - v) / 2

/-- The ratio of `B*`, as the generated row writes it. -/
noncomputable def ratioB (v : ℝ) : ℝ :=
  (((2 : ℝ) + v) + Real.sqrt ((v ^ 2) + ((8 : ℝ) * v))) / (2 : ℝ)

section vp

variable {v : ℝ} (hv0 : 0 < v) (hv1 : v ≤ 1)
include hv0 hv1

/-- Facts about `Real.sqrt (v ^ 2 + 8 * v)` for the slow speed `v`, under `hv0 : 0 < v` and `hv1 : v ≤ 1` (the hypotheses of the enclosing section): the square of the root is `v ^ 2 + 8 * v`, the root lies strictly above `v`, and it is at most `2 + v`. -/
theorem sqrt_facts : Real.sqrt (v ^ 2 + 8 * v) ^ 2 = v ^ 2 + 8 * v ∧
    v < Real.sqrt (v ^ 2 + 8 * v) ∧ Real.sqrt (v ^ 2 + 8 * v) ≤ 2 + v := by
  have hpos : 0 ≤ v ^ 2 + 8 * v := by positivity
  have hsq := Real.sq_sqrt hpos
  have h0 := Real.sqrt_nonneg (v ^ 2 + 8 * v)
  refine ⟨hsq, ?_, ?_⟩
  · nlinarith
  · nlinarith

/-- The reduced speed `vp v` is positive when `hv0 : 0 < v` and `hv1 : v ≤ 1`; this uses that `Real.sqrt (v ^ 2 + 8 * v)` exceeds `v`. -/
theorem vp_pos : 0 < vp v := by
  have := (sqrt_facts hv0 hv1).2.1; unfold vp; linarith

/-- The reduced speed `vp v` is at most `1` when `hv0 : 0 < v` and `hv1 : v ≤ 1`; this uses that `Real.sqrt (v ^ 2 + 8 * v)` is at most `2 + v`. -/
theorem vp_le_one : vp v ≤ 1 := by
  have := (sqrt_facts hv0 hv1).2.2; unfold vp; linarith

/-- `v'² + v v' = 2v`. -/
theorem vp_eq : vp v ^ 2 + v * vp v = 2 * v := by
  have := (sqrt_facts hv0 hv1).1
  unfold vp; nlinarith

/-- The deadline factor: `2/v' + 1/v = ratioB v / v`. -/
theorem ratioB_div : 2 / vp v + 1 / v = ratioB v / v := by
  have hp := vp_pos hv0 hv1
  have he := vp_eq hv0 hv1
  have hs := sqrt_facts hv0 hv1
  -- `2/v' = (√ + v)/(2v)`
  have h2 : 2 / vp v = (Real.sqrt (v ^ 2 + 8 * v) + v) / (2 * v) := by
    rw [div_eq_div_iff hp.ne' (by positivity)]
    unfold vp
    nlinarith [hs.1]
  rw [h2]
  unfold ratioB
  field_simp
  ring

end vp

/-- The discovery time of `B*`. -/
noncomputable def bF (v x : ℝ) : ℝ := if 0 ≤ x then x / vp v else -x / v

/-- `B*`, the fast robot. -/
noncomputable def bR (v x : ℝ) : ℝ → ℝ := follow (fun t => vp v * t) (bF v x) x

/-- `B*`, the slow robot, in its own clock `v t`. -/
noncomputable def br (v x t : ℝ) : ℝ := follow (fun u => (-1) * u) (v * bF v x) x (v * t)

/-- The arrival time of `B*`: `(2/v' + 1/v)|x|`. -/
noncomputable def bArrive (v x : ℝ) : ℝ := (2 / vp v + 1 / v) * |x|

section bstar

variable {v x : ℝ}

/-- The discovery time `bF v x` is nonnegative when `hv0 : 0 < v` and `hv1 : v ≤ 1`: in either branch of `bF`, the numerator is nonnegative and the denominator (`vp v` when `0 ≤ x`, `v` otherwise) is positive. -/
theorem bF_nonneg (hv0 : 0 < v) (hv1 : v ≤ 1) : 0 ≤ bF v x := by
  have := vp_pos hv0 hv1
  unfold bF; split_ifs with h
  · exact div_nonneg h this.le
  · exact div_nonneg (by linarith) hv0.le

/-- The fast robot `bR v x` starts at the origin: `bR v x 0 = 0` when `hv0 : 0 < v` and `hv1 : v ≤ 1`, since `0 ≤ bF v x` puts time `0` in the reference phase `fun t => vp v * t`. -/
theorem bR_origin (hv0 : 0 < v) (hv1 : v ≤ 1) : bR v x 0 = 0 := by
  unfold bR; rw [follow_le (bF_nonneg hv0 hv1)]; ring

/-- The slow robot `br v x` starts at the origin: `br v x 0 = 0` when `hv0 : 0 < v` and `hv1 : v ≤ 1`, since `0 ≤ v * bF v x` puts the scaled time `v * 0` in the reference phase `fun u => (-1) * u`. -/
theorem br_origin (hv0 : 0 < v) (hv1 : v ≤ 1) : br v x 0 = 0 := by
  unfold br; rw [mul_zero, follow_le (mul_nonneg hv0.le (bF_nonneg hv0 hv1))]; ring

/-- The fast robot `bR v x` moves at unit speed (is `Lip1`) when `hv0 : 0 < v` and `hv1 : v ≤ 1`: its reference motion `fun t => vp v * t` is `Lip1` because `0 < vp v ≤ 1`, and `follow` preserves this. -/
theorem bR_lip (hv0 : 0 < v) (hv1 : v ≤ 1) : Lip1 (bR v x) :=
  follow_lip (lip1_linear (by rw [abs_of_pos (vp_pos hv0 hv1)]; exact vp_le_one hv0 hv1)) _ _

/-- The slow robot `br v x` moves at speed at most `v` between times `s` and `t`, under `hv0 : 0 < v`, `hs : 0 ≤ s` and `hst : s ≤ t`: the underlying `follow` motion `fun u => (-1) * u` is unit-speed in its own clock `v * t`. -/
theorem br_lip (hv0 : 0 < v) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    |br v x t - br v x s| ≤ v * (t - s) := by
  have := follow_lip (lip1_linear (v := -1) (by norm_num)) (v * bF v x) x (v * s) (v * t)
    (by positivity) (by nlinarith)
  unfold br
  linarith [show v * t - v * s = v * (t - s) by ring]

/-- If at time `s` the fast robot `bR v x` has diverged from its reference motion `fun t => vp v * t` (hypothesis `h : bR v x s ≠ vp v * s`), then the discovery time has passed: `bF v x < s`. -/
theorem bR_div {s : ℝ} (h : bR v x s ≠ vp v * s) : bF v x < s := follow_ne h

/-- If at time `s` the slow robot `br v x` has diverged from its reference motion `fun t => (-1) * (v * t)` (hypothesis `h : br v x s ≠ (-1) * (v * s)`), then, under `hv0 : 0 < v`, the discovery time has passed: `bF v x < s`. -/
theorem br_div (hv0 : 0 < v) {s : ℝ} (h : br v x s ≠ (-1) * (v * s)) : bF v x < s :=
  lt_of_mul_lt_mul_left (follow_ne h) hv0.le

/-- When `h : 0 ≤ x`, the discovery time of `B*` for target `x` is `x / vp v`: the fast robot `R` reaches `x` at this time at its reduced speed `vp v`. -/
theorem bF_pos_eq (h : 0 ≤ x) : bF v x = x / vp v := by unfold bF; simp only [h, ↓reduceIte]

/-- When `h : x < 0`, the discovery time of `B*` for target `x` is `-x / v`: the slow robot `r` reaches `x` at this time at speed `v`. -/
theorem bF_neg_eq (h : x < 0) : bF v x = -x / v := by
  unfold bF; simp only [not_le.mpr h, ↓reduceIte]

/-- The finder: `R` if `x ≥ 0`, `r` otherwise, is at `x` at `bF`. -/
theorem b_found (hv0 : 0 < v) (hv1 : v ≤ 1) :
    (0 ≤ x → bR v x (bF v x) = x) ∧ (x < 0 → br v x (bF v x) = x) := by
  have hp := vp_pos hv0 hv1
  refine ⟨fun h => ?_, fun h => ?_⟩
  · unfold bR; rw [follow_le le_rfl, bF_pos_eq h]; field_simp
  · unfold br; rw [follow_le le_rfl, bF_neg_eq h]; field_simp

theorem bArrive_nonneg (hv0 : 0 < v) (hv1 : v ≤ 1) : 0 ≤ bArrive v x := by
  have := vp_pos hv0 hv1
  unfold bArrive; positivity

theorem F_le_arrive (hv0 : 0 < v) (hv1 : v ≤ 1) : bF v x ≤ bArrive v x := by
  have hp := vp_pos hv0 hv1
  unfold bArrive
  by_cases h : 0 ≤ x
  · rw [bF_pos_eq h, abs_of_nonneg h]
    have : x / vp v ≤ 2 / vp v * x := by
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hp]; linarith
    have : 0 ≤ 1 / v * x := by positivity
    nlinarith
  · rw [bF_neg_eq (not_le.mp h), abs_of_neg (not_le.mp h)]
    have : 0 ≤ 2 / vp v * -x := mul_nonneg (by positivity) (by linarith)
    have e : -x / v = 1 / v * -x := by ring
    linarith

/-- **Both robots of `B*` are at the target at `bArrive`.** -/
theorem bR_arrive (hv0 : 0 < v) (hv1 : v ≤ 1) : bR v x (bArrive v x) = x := by
  have hp := vp_pos hv0 hv1
  have he := vp_eq hv0 hv1
  unfold bR
  apply follow_arrive (F_le_arrive hv0 hv1)
  by_cases h : 0 ≤ x
  · rw [bF_pos_eq h, show vp v * (x / vp v) = x by field_simp, sub_self, abs_zero]
    have := F_le_arrive (x := x) hv0 hv1
    rw [bF_pos_eq h] at this
    linarith
  · have hx' : x < 0 := not_le.mp h
    have key : 2 / vp v = 1 + vp v / v := by
      rw [div_eq_iff hp.ne']; field_simp; nlinarith
    have hpos : 0 ≤ vp v * (-x / v) := mul_nonneg hp.le (div_nonneg (by linarith) hv0.le)
    rw [bF_neg_eq hx', abs_of_neg (by linarith)]
    unfold bArrive
    rw [abs_of_neg hx', key]
    apply le_of_eq
    ring

theorem br_arrive (hv0 : 0 < v) (hv1 : v ≤ 1) : br v x (bArrive v x) = x := by
  have hp := vp_pos hv0 hv1
  have hle := F_le_arrive (x := x) hv0 hv1
  unfold br
  apply follow_arrive (by nlinarith)
  by_cases h : 0 ≤ x
  · rw [bF_pos_eq h]
    unfold bArrive
    rw [abs_of_nonneg h, show x - (-1) * (v * (x / vp v)) = x + v * (x / vp v) by ring,
      abs_of_nonneg (by positivity)]
    apply le_of_eq
    field_simp
    ring
  · rw [bF_neg_eq (not_le.mp h), show (-1) * (v * (-x / v)) = x by field_simp, sub_self,
      abs_zero]
    rw [bF_neg_eq (not_le.mp h)] at hle
    nlinarith

end bstar

/-! ## 3. The combined strategy -/

/-- The threshold `√17 − 4`. -/
noncomputable def thr : ℝ := Real.sqrt 17 - 4

theorem thr_facts : 0 < thr ∧ thr < 1 / 3 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 17 by norm_num)
  have h0 := Real.sqrt_nonneg 17
  unfold thr
  constructor <;> nlinarith

/-- `A*` below the threshold, `B*` above. -/
noncomputable def wpos (v x : ℝ) (i : Fin 2) : ℝ → ℝ :=
  if v ≤ thr then TwoSpeedsBampas.pos v x i
  else if i.val = 0 then bR v x else br v x

/-- The reference motions (before any discovery). -/
noncomputable def wref (v : ℝ) (i : Fin 2) : ℝ → ℝ :=
  if v ≤ thr then (if i.val = 0 then Y (aOf v) else Z (aOf v))
  else if i.val = 0 then (fun t => vp v * t) else (fun t => (-1) * (v * t))

/-- The ratio of the row: `(1+3v)/(1−v)` up to `√17 − 4`, `(2+v+√(v²+8v))/2` above. -/
noncomputable def wratio (v : ℝ) : ℝ :=
  if v ≤ (Real.sqrt ((17 : ℝ)) - (4 : ℝ)) then
    (((1 : ℝ) + ((3 : ℝ) * v)) / ((1 : ℝ) - v)) else ratioB v

theorem wpos_lo {v x : ℝ} (h : v ≤ thr) :
    wpos v x 0 = posR (aOf v) x ∧ wpos v x 1 = posr (aOf v) x := by
  simp [wpos, TwoSpeedsBampas.pos, h]

theorem wpos_hi {v x : ℝ} (h : ¬ v ≤ thr) : wpos v x 0 = bR v x ∧ wpos v x 1 = br v x := by
  simp [wpos, h]

theorem wref_lo {v : ℝ} (h : v ≤ thr) : wref v 0 = Y (aOf v) ∧ wref v 1 = Z (aOf v) := by
  simp [wref, h]

theorem wref_hi {v : ℝ} (h : ¬ v ≤ thr) :
    wref v 0 = (fun t => vp v * t) ∧ wref v 1 = (fun t => (-1) * (v * t)) := by
  simp [wref, h]

/-- **The wireless strategy.** -/
noncomputable def wstrat : SearchStrategy := speedPlan wpos wratio

theorem wstrat_admissible :
    Admissible MobilityMatters.Survey.Evacuation.Models.parts_line_two_speeds_wireless wstrat := by
  refine speedPlan_admissible wpos wratio _ .wireless rfl rfl rfl (Or.inr (Or.inr ⟨rfl, rfl⟩))
    (show Problems.RobotsTwo 2 from rfl) wref ?_ ?_ ?_ ?_ rfl
    Model.Algorithm.Deterministic.admitsCoinFree
  · intro v x hv0 hv1 hx i
    obtain ⟨ha0, ha, -⟩ := aOf_facts hv0
    by_cases h1 : v ≤ thr
    · rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with hi | hi <;> subst hi
      · rw [(wpos_lo h1).1]; exact posR_origin ha0 ha hx
      · rw [(wpos_lo h1).2]; exact posr_origin ha0 ha hx
    · rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with hi | hi <;> subst hi
      · rw [(wpos_hi h1).1]; exact bR_origin hv0 hv1
      · rw [(wpos_hi h1).2]; exact br_origin hv0 hv1
  · intro v x hv0 hv1 hx
    obtain ⟨ha0, ha, -⟩ := aOf_facts hv0
    by_cases h1 : v ≤ thr
    · rw [(wpos_lo h1).1]; exact posR_lip ha0 ha hx
    · rw [(wpos_hi h1).1]; exact bR_lip hv0 hv1
  · intro v x hv0 hv1 hx s t hs hst
    obtain ⟨ha0, ha, hav⟩ := aOf_facts hv0
    by_cases h1 : v ≤ thr
    · rw [(wpos_lo h1).2]
      exact (posr_lip ha0 ha hs hst).trans (by nlinarith)
    · rw [(wpos_hi h1).2]; exact br_lip hv0 hs hst
  · intro v x hv0 hv1 hx i s hne
    obtain ⟨ha0, ha, -⟩ := aOf_facts hv0
    by_cases h1 : v ≤ thr
    · have hF0 := F_nonneg ha0 ha hx
      have hfd : wpos v x 0 (Fx (aOf v) x) = x := by
        rw [(wpos_lo h1).1]; exact posR_found ha0 ha hx
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with hi | hi <;> subst hi
      · rw [(wpos_lo h1).1, (wref_lo h1).1] at hne
        have hlt := posR_div ha0 ha hx hne
        exact ⟨0, _, hF0, hlt.le, hfd, show Fx (aOf v) x ≤ s from hlt.le⟩
      · rw [(wpos_lo h1).2, (wref_lo h1).2] at hne
        have hlt := posr_div ha0 hne
        have hle := (F_le_M ha0 ha hx).trans hlt.le
        exact ⟨0, _, hF0, hle, hfd, show Fx (aOf v) x ≤ s from hle⟩
    · have hF0 := bF_nonneg (x := x) hv0 hv1
      have hfd : ∃ j : Fin 2, wpos v x j (bF v x) = x := by
        by_cases hx0 : 0 ≤ x
        · exact ⟨0, by rw [(wpos_hi h1).1]; exact (b_found hv0 hv1).1 hx0⟩
        · exact ⟨1, by rw [(wpos_hi h1).2]; exact (b_found hv0 hv1).2 (not_le.mp hx0)⟩
      obtain ⟨j, hj⟩ := hfd
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with hi | hi <;> subst hi
      · rw [(wpos_hi h1).1, (wref_hi h1).1] at hne
        have hlt := bR_div hne
        exact ⟨j, _, hF0, hlt.le, hj, show bF v x ≤ s from hlt.le⟩
      · rw [(wpos_hi h1).2, (wref_hi h1).2] at hne
        have hlt := br_div hv0 hne
        exact ⟨j, _, hF0, hlt.le, hj, show bF v x ≤ s from hlt.le⟩

/-- **Both robots reach the target within the ratio**, normalised by the slow speed. -/
theorem wstrat_reaches {v x : ℝ} (hv0 : 0 < v) (hv1 : v ≤ 1) (hx : 1 ≤ |x|) (i : Fin 2) :
    ∃ t, 0 ≤ t ∧ t ≤ wratio v / v * |x| ∧ wpos v x i t = x := by
  obtain ⟨ha0, ha, -⟩ := aOf_facts hv0
  by_cases h1 : v ≤ thr
  · have hth := thr_facts
    have hr : wratio v / v = Bof (aOf v) := by
      rw [← ratio_div hv0 hv1, min_eq_right hv1]
      unfold wratio ratioOf
      have h1' : v ≤ Real.sqrt 17 - 4 := h1
      have h3 : v ≤ (1 : ℝ) / 3 := by linarith [hth.2]
      simp only [h1', h3, ↓reduceIte]
    rw [hr]
    have hF0 := F_nonneg ha0 ha hx
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with hi | hi <;> subst hi
    · refine ⟨Fx (aOf v) x, hF0,
        ((F_le_M ha0 ha hx).trans (M_le_arrive ha0)).trans (arrive_le ha0 ha hx), ?_⟩
      rw [(wpos_lo h1).1]; exact posR_found ha0 ha hx
    · refine ⟨arrive (aOf v) x, hF0.trans ((F_le_M ha0 ha hx).trans (M_le_arrive ha0)),
        arrive_le ha0 ha hx, ?_⟩
      rw [(wpos_lo h1).2]; exact posr_arrive ha0
  · have hr : wratio v / v * |x| = bArrive v x := by
      unfold wratio bArrive
      have h1' : ¬ v ≤ Real.sqrt 17 - 4 := h1
      simp only [h1', ↓reduceIte]
      rw [ratioB_div hv0 hv1]
    rw [hr]
    refine ⟨bArrive v x, bArrive_nonneg hv0 hv1, le_rfl, ?_⟩
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with hi | hi <;> subst hi
    · rw [(wpos_hi h1).1]; exact bR_arrive hv0 hv1
    · rw [(wpos_hi h1).2]; exact br_arrive hv0 hv1

/-! ## 4. The row -/

/-- The algorithm in the model of the wireless evacuation variant. -/
noncomputable def wAlgo :
    MobilityMatters.Survey.Evacuation.Models.model_line_two_speeds_wireless.Algo :=
  ⟨wstrat, wstrat_admissible⟩

theorem w_solves (w : MobilityMatters.Survey.Evacuation.Models.model_line_two_speeds_wireless.World) :
    MobilityMatters.Survey.Evacuation.Models.model_line_two_speeds_wireless.Solves wAlgo w := by
  intro i _
  obtain ⟨h0, hv0, hv1⟩ := speeds_of
    (P := MobilityMatters.Survey.Evacuation.Models.parts_line_two_speeds_wireless) rfl rfl w.2
  obtain ⟨hx, hdist, hpt, hmem⟩ := line_facts
    (P := MobilityMatters.Survey.Evacuation.Models.parts_line_two_speeds_wireless) rfl w.2
  obtain ⟨t, ht0, ht, hp⟩ := wstrat_reaches hv0 hv1 hx i
  refine ⟨t, ht0, ?_, w.1.hidden, hmem, ?_⟩
  · show t ≤ wratio (w.1.speeds 1) * dist w.1.start w.1.hidden /
      min (w.1.speeds 0) (w.1.speeds 1)
    rw [h0, min_eq_right hv1, hdist, mul_div_right_comm]
    exact ht
  · change (!₂[wpos (w.1.speeds 1) (w.1.hidden 0) i t, 0] : E) = w.1.hidden
    rw [hp, hpt]

/-- **[Bampas2019Speeds] Theorem 4.8, the upper half** — the generated row (restored on
11 Nov 2026), exactly: `A*` up to `√17 − 4`, `B*` above. -/
theorem obligation_Bampas2019Speeds_line_two_speeds_wireless_0 :
    Claims.evacuation.obligation_Bampas2019Speeds_line_two_speeds_wireless_0
      MobilityMatters.Survey.Evacuation.Models.model_line_two_speeds_wireless
      MobilityMatters.Survey.Evacuation.Models.model_line_two_speeds_wireless_assumptions := by
  have hk : RobotsOk MobilityMatters.Survey.Evacuation.Models.parts_line_two_speeds_wireless 2 :=
    (show Problems.RobotsTwo 2 from rfl)
  have hw := wellFormed_instanceOf MobilityMatters.Survey.Evacuation.Models.parts_line_two_speeds_wireless .line .one 2 hk
    (by norm_num) (exitsOne_ok_instanceOf _ _ _) (line_ok_instanceOf _ _) (by first | trivial | exact ⟨fun _ => one_pos, fun _ => rfl⟩ | exact ⟨fun _ => one_pos, rfl, le_rfl, fun _ _ => rfl⟩) (by first | trivial | exact fun h => nomatch h)
  refine ⟨wAlgo, trivial, trivial, trivial, ⟨⟨_, hw⟩, rfl, ?_⟩,
    fun w _ _ => ⟨w_solves w, le_of_eq ?_⟩⟩
  · have h1 : MobilityMatters.Survey.Evacuation.Models.model_line_two_speeds_wireless.realParam
        (.speedOf 1) ⟨_, hw⟩ = 1 := rfl
    beta_reduce
    rw [h1]
    have h := Real.sq_sqrt (show (0 : ℝ) ≤ 17 by norm_num)
    have h0 := Real.sqrt_nonneg 17
    refine ⟨by norm_num, le_rfl, Or.inr ?_⟩
    nlinarith
  · change wstrat.dist.expect (fun _ => wratio (w.1.speeds 1)) = _
    rw [SearchDistribution.expect_const]
    rfl

#print axioms obligation_Bampas2019Speeds_line_two_speeds_wireless_0

end MobilityMatters.Survey.LinearSearch.TwoSpeedsWireless
