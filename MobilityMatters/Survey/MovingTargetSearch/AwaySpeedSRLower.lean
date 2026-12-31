module

public import MobilityMatters.Techniques.LineSearch.SenderReceiver
public import MobilityMatters.Survey.MovingTargetSearch.Strategies

@[expose] public section

/-!
# A sender and a receiver, target moving away, speed known: the lower bound `3 + 2√2` at `u = 0`
(11 Nov 2026)

The row `obligation_lb_Czyzowicz2021GroupEvacuation_line_two_sr_away_speed_0` of the variant
`line-two-sr-away-speed`: at the speed `u = 0` every strategy that captures every target claims
ratios that come arbitrarily close to `3 + 2√2` ([Czyzowicz2021GroupEvacuation] Theorem 10, the
static case (Theorem 14 of that paper is a step of its proof), which the survey cites as the bottleneck of one-way communication).

**The reduction.**  At `u = 0` the target is a static point at `x = ±d`, `|x| ≥ 1`, the robots
know only `u` (the same in every such instance), and capturing means that every robot stands on
it by `T · |x|` (`optTime = d`).  So the runs of a moving-target strategy on the instances
`staticInst k x` are the runs of a sender/receiver evacuation strategy on the line in the sense of
`EvacuationRows.LineSRLower.SRRuns` (unit speed, causality, the channel of the sender), and the
deb lane's theorem `SRRuns.ratio_ge` applies: if every claimed ratio at `u = 0` were below
`3 + 2√2 - ε`, the runs would have the ratio `3 + 2√2 - ε`, a contradiction.

The solver in the same model is Jawhar et al.'s strategy (`Rows.obligation_Jawhar2025Linear_
line_two_sr_away_speed_0`), whose ratio at `u = 0` is `(√2+1)/(√2-1) = 3 + 2√2`; the survey
records no optimality row for this variant (the measure is "unknown" for `u > 0`).
-/

namespace MobilityMatters.Survey.MovingTargetSearch.AwaySpeedSRLower

open MobilityMatters.Formalization MobilityMatters.Search MobilityMatters.Assemble.MovingTarget
open MobilityMatters.Assemble.Search (rayPoint starPlane)
open MobilityMatters.Survey.MovingTargetSearch.Models
open MobilityMatters.Survey.EvacuationRows.LineSRLower

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-! ## (a) The static instances -/

/-- The target standing at `x` on the line (`u = 0`, moving away). -/
noncomputable def staticInst (k : ℕ) (x : ℝ) : MTInstance :=
  ⟨k, 2, if 0 ≤ x then 0 else 1, false, |x|, 0⟩

/-- The static instance at `x` is well formed for the axes of `line-two-sr-away-speed` when the
team has `k = 2` robots and `1 ≤ |x|`: two robots, the line (ray `0` or `1` of two), the target
moves away, starts at distance `|x| ≥ 1`, and has speed `0`, so `0 ≤ u` and, as it moves away,
`u < 1`. Used in `runsOf` (fields `start`, `speed`, `line`, `weak`, `fcausal`) and in `lb_row`
to build the world `w`. -/
theorem staticInst_wf (k : ℕ) (hk : k = 2) (x : ℝ) (hx : 1 ≤ |x|) :
    WellFormed axes_line_two_sr_away_speed (staticInst k x) := by
  refine ⟨hk, ⟨rfl, ?_⟩, rfl, hx, ?_, ?_⟩
  · show (if 0 ≤ x then 0 else 1) < 2
    split_ifs <;> norm_num
  · show (0 : ℝ) ≤ 0
    exact le_rfl
  · intro _
    show (0 : ℝ) < 1
    exact one_pos

/-- At every time `t` the target of `staticInst k x` stands at the point `(x, 0)`: ray `0` at
distance `x` when `0 ≤ x`, ray `1` at distance `-x` otherwise, and speed `0`. Used in `runsOf`
(fields `solve`, `weak`, `fcausal`) to turn capture and meetings into positions on the line. -/
theorem staticInst_pos (k : ℕ) (x t : ℝ) : targetPos (staticInst k x) t = !₂[x, 0] := by
  unfold targetPos targetDist staticInst
  simp only [Bool.false_eq_true, ite_false, zero_mul, add_zero]
  split_ifs with h
  · rw [rayPoint_two_zero, abs_of_nonneg h]
  · rw [rayPoint_two_one, abs_of_neg (not_le.mp h), neg_neg]

/-- The optimal time of the static instance at `x` is its distance `|x|`. Used in `lb_row` to
rewrite the capture bound `t ≤ T · optTime` as `t ≤ T · |x|`. -/
theorem staticInst_optTime (k : ℕ) (x : ℝ) : optTime (staticInst k x) = |x| := by
  unfold optTime staticInst
  simp

/-- Any two static instances look the same to the robots (`SameKnown` for the axes' knowledge):
the same number of robots `k` and of rays `m = 2`; the distance clause holds vacuously since the
robots do not know the distance (`knowsDistance` is false here); and the speeds agree when known,
both being `0`. The ray index may differ. Used in `runsOf` (fields `weak` and `fcausal`), where it
is passed to the communication field of `Admissible`. -/
theorem staticInst_same (k : ℕ) (x y : ℝ) :
    SameKnown axes_line_two_sr_away_speed.knowledge (staticInst k x) (staticInst k y) :=
  ⟨rfl, rfl, fun h => by simp [axes_line_two_sr_away_speed, knowsDistance] at h, fun _ => rfl⟩

/-- A point of the line (the star of two rays) has second coordinate `0`. -/
theorem coord_one_of_star {p : E} (hp : p ∈ starPlane 2) : p 1 = 0 := by
  obtain ⟨i, r, rfl, -⟩ := hp
  have h : Real.sin (2 * Real.pi * (i : ℝ) / 2) = 0 := by
    rw [show 2 * Real.pi * (i : ℝ) / 2 = (i : ℝ) * Real.pi by ring, Real.sin_nat_mul_pi]
  simp [rayPoint, h]

/-! ## (b) The runs of a strategy at `u = 0` are sender/receiver evacuation runs -/

/-- The runs of an admissible strategy on the static instances, when it captures every static
target at `x` by `c · |x|`.  A robot is *F* when it is a sender or there is no sender. -/
noncomputable def runsOf (alg : MTStrategy) (hadm : Admissible axes_line_two_sr_away_speed alg)
    (c : ℝ) (hcap : ∀ x, 1 ≤ |x| → ∃ t, 0 ≤ t ∧ t ≤ c * |x| ∧
      Captured alg (staticInst alg.k x) t) : SRRuns alg.k where
  γ x := alg.γ (staticInst alg.k x)
  T := c
  F i := ∀ j, j ∈ alg.senders → i ∈ alg.senders
  pos := by have : alg.k = 2 := hadm.1; omega
  start x hx i := hadm.2.1 _ (staticInst_wf _ hadm.1 x hx) i
  speed x hx := hadm.2.2.1 _ (staticInst_wf _ hadm.1 x hx)
  line x hx i t ht := coord_one_of_star (hadm.2.2.2.1 _ (staticInst_wf _ hadm.1 x hx) i t ht)
  solve x hx i := by
    obtain ⟨t, ht0, htc, hc⟩ := hcap x hx
    exact ⟨t, ht0, htc, (hc i).trans (staticInst_pos _ x t)⟩
  weak x y hx hy i s hs hne := by
    obtain ⟨j, v, hv0, hvs, hm | hm⟩ :=
      CommOk.met (hadm.2.2.2.2 _ _ (staticInst_wf _ hadm.1 x hx) (staticInst_wf _ hadm.1 y hy))
        (staticInst_same _ x y) i s hs hne
    · exact ⟨j, v, hv0, hvs, Or.inl (hm.trans (staticInst_pos _ x v))⟩
    · exact ⟨j, v, hv0, hvs, Or.inr (hm.trans (staticInst_pos _ y v))⟩
  fcausal x y hx hy i hF s hs hne := by
    obtain ⟨j, v, hv0, hvs, ⟨hL, hm⟩ | ⟨hL, hm⟩⟩ :=
      hadm.2.2.2.2 _ _ (staticInst_wf _ hadm.1 x hx) (staticInst_wf _ hadm.1 y hy)
        (staticInst_same _ x y) i s hs hne
    · refine ⟨j, v, hv0, hvs, Or.inl ⟨hm.trans (staticInst_pos _ x v), ?_⟩⟩
      rcases hL with hL | ⟨hj, hi, -⟩
      · exact hL
      · exact absurd (hF j hj) hi
    · refine ⟨j, v, hv0, hvs, Or.inr ⟨hm.trans (staticInst_pos _ y v), ?_⟩⟩
      rcases hL with hL | ⟨hj, hi, -⟩
      · exact hL
      · exact absurd (hF j hj) hi
  partner i j' hNi hne := by
    have hk : alg.k = 2 := hadm.1
    push Not at hNi
    obtain ⟨j, hj, hi⟩ := hNi
    have hji : j ≠ i := fun h => hi (h ▸ hj)
    have : j' = j := by
      apply Fin.ext
      have h1 := j.isLt; have h2 := j'.isLt; have h3 := i.isLt
      have h4 : j.val ≠ i.val := fun h => hji (Fin.ext h)
      have h5 : j'.val ≠ i.val := fun h => hne (Fin.ext h)
      omega
    intro _ _
    rw [this]; exact hj

/-- **A strategy that captures every static target within `c` has `3 + 2√2 ≤ c`.** -/
theorem ratio_ge_of (alg : MTStrategy) (hadm : Admissible axes_line_two_sr_away_speed alg)
    (c : ℝ) (hcap : ∀ x, 1 ≤ |x| → ∃ t, 0 ≤ t ∧ t ≤ c * |x| ∧
      Captured alg (staticInst alg.k x) t) : 3 + 2 * Real.sqrt 2 ≤ c :=
  (runsOf alg hadm c hcap).ratio_ge

/-! ## (c) The row -/

/-- **Row `lb_Czyzowicz2021GroupEvacuation_line_two_sr_away_speed_0`** (`3 + 2√2` at `u = 0`),
exactly as generated. -/
theorem lb_row :
    Claims.moving_target_search.obligation_lb_Czyzowicz2021GroupEvacuation_line_two_sr_away_speed_0
      model_line_two_sr_away_speed model_line_two_sr_away_speed_assumptions := by
  intro alg hsol w₀ _ hD ε hε
  by_contra hno
  push Not at hno
  have hc := ratio_ge_of alg.1 alg.2 (3 + 2 * Real.sqrt 2 - ε) (fun x hx => by
    let w : model_line_two_sr_away_speed.World :=
      ⟨staticInst alg.1.k x, staticInst_wf _ alg.2.1 x hx⟩
    have hp : model_line_two_sr_away_speed.realParam .targetSpeed w =
        model_line_two_sr_away_speed.realParam .targetSpeed w₀ :=
      (show model_line_two_sr_away_speed.realParam .targetSpeed w = 0 from rfl).trans hD.symm
    have hlt : alg.1.T (staticInst alg.1.k x) < 3 + 2 * Real.sqrt 2 - ε := hno w rfl hp
    obtain ⟨t, ht0, htT, hcap⟩ := hsol w rfl
    have htT' : t ≤ alg.1.T (staticInst alg.1.k x) * |x| := by
      have := htT
      rwa [staticInst_optTime] at this
    exact ⟨t, ht0, htT'.trans (mul_le_mul_of_nonneg_right hlt.le (abs_nonneg x)), hcap⟩)
  linarith

/-- **The row with a solver in the same model**: Jawhar et al.'s strategy (Algorithm 3,
Theorem 4 of [Jawhar2025Linear]), proved in `Strategies.lean`. -/
theorem obligation_lb_Czyzowicz2021GroupEvacuation_line_two_sr_away_speed_0_nonvacuous :
    Claims.moving_target_search.obligation_lb_Czyzowicz2021GroupEvacuation_line_two_sr_away_speed_0
        model_line_two_sr_away_speed model_line_two_sr_away_speed_assumptions ∧
      ∃ u : model_line_two_sr_away_speed.Algo, ∀ w, model_line_two_sr_away_speed.admits u w →
        model_line_two_sr_away_speed.Solves u w := by
  refine ⟨lb_row, ?_⟩
  obtain ⟨u, -, -, -, -, hs⟩ := Proofs.Rows.obligation_Jawhar2025Linear_line_two_sr_away_speed_0
  exact ⟨u, fun w hw => (hs w hw trivial).1⟩

#print axioms obligation_lb_Czyzowicz2021GroupEvacuation_line_two_sr_away_speed_0_nonvacuous

end MobilityMatters.Survey.MovingTargetSearch.AwaySpeedSRLower
