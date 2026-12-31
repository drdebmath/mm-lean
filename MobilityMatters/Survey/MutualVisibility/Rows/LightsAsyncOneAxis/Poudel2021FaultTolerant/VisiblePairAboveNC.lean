module

public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgressCoreNC
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.SafetyNC
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.SeenRayNC
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.FinalStartNC
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.RecordNC
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.LowerFinalNC

@[expose] public section

/-!
# Mutual visibility, Lights ASYNC one axis ([Poudel2021FaultTolerant] Lemmas 5.1-5.3, 5.7): `c`, `b` line-mates above `a`'s line (`poudelProgNC`)

Stub of hub task #1789 (split), proved in hub task #1792.  Status: PROVED (CONDITIONAL on the
sibling pieces of #1790 that are still stubs when this file is submitted: `SeenRayNC.seen_ray`,
`FinalStartNC.final_at_start`, `RecordNC.moved_record`, `LowerFinalNC.lower_final`).

| source | Lean name | status |
|---|---|---|
| [Poudel2021FaultTolerant] Lemmas 5.1-5.3, 5.7 (f = 0), one start-height case | `visible_pair_above` | PROVED (conditional as above) |
| Alg. 4 l. 7, 10, 20-23, 28-31 (the `shadowA` cap): a move point is collinear with no two robots on rays beyond seen robots | `nc_cross` (`cross_core`) | PROVED |
| Lemma 5.1 on one line (p. 131): an `Off` unblocked robot of the line of `c` never looks while `c` is off its start and not `Final` | `hidden_transit` | PROVED (conditional as above) |
| helpers | `coll0`, `injt_of`, `pa_height`, `moved_below`, `side_rho`, `not_endpoint_of`, `not_endpoint_rho`, `ray_of` | PROVED |

One case of `ProgressVisibleNC.visible_of_halted`: once every robot has terminated, no robot `c`
lies on the open segment between two others `a`, `b`, when `c`, `b` on one start line strictly above that of `a`.

Proof.  `b` and `c` are `Final` and off their starts (`final_at_start`); let `s_b` be the snapshot
of `b`'s move (`moved_record`); `a` is `Final` there (`lower_final`).
* If `c` was off its start at `s_b`, it was `Final` (`hidden_transit`), so `a` and `c` did not move
  after `s_b` and `GeometryNC.destNCσ_sees_all` (rays from `seen_ray`) keeps `c` off the segment
  from `b`'s final point to `a`.
* Otherwise `b` moved away from `c` and, `b` being at its start at `c`'s snapshot `s_c`, `c` moved
  away from `b` (`SafetyNC.nc_side_left/right`, `GeometryNC.destNCσ_side`).  The line through the
  final points of `a`, `c`, `b` then meets the start line of `b`, `c` at a point `Z` beyond `b`, on
  a ray from `c`'s start through a robot `c` saw; with `a` on a ray too, `nc_cross` says the final
  point of `c` is not on that line.
-/

namespace MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.VisiblePairAboveNC

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgramNC
open MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgressCoreNC

/-- Collinearity of `q` on the line through `A` and `z = A + μ (B - A)`. -/
theorem coll0 (A0 A1 B0 B1 q0 q1 z0 z1 θ μ : ℝ) (h0 : q0 = (1 - θ) * A0 + θ * B0)
    (h1 : q1 = (1 - θ) * A1 + θ * B1) (h2 : z0 = A0 + μ * (B0 - A0))
    (h3 : z1 = A1 + μ * (B1 - A1)) : (A0 - q0) * (z1 - q1) - (A1 - q1) * (z0 - q0) = 0 := by
  subst h0 h1 h2 h3
  ring

/-- The real algebra behind `nc_cross`. -/
theorem cross_core (X0 X1 Y0 Y1 α β t ε σ κ : ℝ) (hα : 1 ≤ α) (hβ : 1 ≤ β) (ht0 : 0 < t)
    (ht1 : t ≤ 1) (hε : 0 < ε) (hκ : 0 < κ) (hκ1 : 1 ≤ κ) (hσ : σ = 1 ∨ σ = -1)
    (hslX : κ * X0 ≠ σ * (-X1))
    (hsh : X0 * Y1 - X1 * Y0 ≠ 0 →
      4 * ε * ((|X0| + |X1|) + (|Y0| + |Y1|)) ≤ |X0 * Y1 - X1 * Y0|)
    (hLx : 0 < |X0| + |X1|) (hne : ¬ (α * X0 = β * Y0 ∧ α * X1 = β * Y1))
    (hC0 : (α * X0 - t * (ε / 2 * (σ / κ))) * (β * Y1 - t * (-(ε / 2))) -
      (α * X1 - t * (-(ε / 2))) * (β * Y0 - t * (ε / 2 * (σ / κ))) = 0) : False := by
  have hα0 : 0 < α := by linarith
  have hβ0 : 0 < β := by linarith
  have key : α * β * (X0 * Y1 - X1 * Y0) =
      t * (α * (X0 * (-(ε / 2)) - X1 * (ε / 2 * (σ / κ))) -
        β * (Y0 * (-(ε / 2)) - Y1 * (ε / 2 * (σ / κ)))) := by
    linear_combination hC0
  by_cases hC : X0 * Y1 - X1 * Y0 = 0
  · have h1 : α * (X0 * (-(ε / 2)) - X1 * (ε / 2 * (σ / κ))) =
        β * (Y0 * (-(ε / 2)) - Y1 * (ε / 2 * (σ / κ))) := by
      have h2 : t * (α * (X0 * (-(ε / 2)) - X1 * (ε / 2 * (σ / κ))) -
          β * (Y0 * (-(ε / 2)) - Y1 * (ε / 2 * (σ / κ)))) = 0 := by
        linear_combination -key + α * β * hC
      have h3 := (mul_eq_zero.1 h2).resolve_left ht0.ne'
      linarith
    have hXd : X0 * (-(ε / 2)) - X1 * (ε / 2 * (σ / κ)) ≠ 0 := by
      have e : X0 * (-(ε / 2)) - X1 * (ε / 2 * (σ / κ)) =
          -(ε / (2 * κ)) * (κ * X0 - σ * (-X1)) := by
        field_simp
        ring
      rw [e]
      exact mul_ne_zero (neg_ne_zero.2 (by positivity)) (sub_ne_zero.2 hslX)
    have hu : α * (X0 * (-(ε / 2)) - X1 * (ε / 2 * (σ / κ))) ≠ 0 := mul_ne_zero hα0.ne' hXd
    have huw : (α * X0) * (β * Y1) - (α * X1) * (β * Y0) = 0 := by linear_combination α * β * hC
    have hed : (α * X0 - β * Y0) * (-(ε / 2)) - (α * X1 - β * Y1) * (ε / 2 * (σ / κ)) = 0 := by
      linear_combination h1
    have e0 : (α * X0 - β * Y0) * (α * (X0 * (-(ε / 2)) - X1 * (ε / 2 * (σ / κ)))) = 0 := by
      linear_combination (α * X0) * hed - (ε / 2 * (σ / κ)) * huw
    have e1 : (α * X1 - β * Y1) * (α * (X0 * (-(ε / 2)) - X1 * (ε / 2 * (σ / κ)))) = 0 := by
      linear_combination (α * X1) * hed - (-(ε / 2)) * huw
    apply hne
    constructor
    · have := (mul_eq_zero.1 e0).resolve_right hu
      linarith
    · have := (mul_eq_zero.1 e1).resolve_right hu
      linarith
  · have hb := hsh hC
    have hσabs : |σ| = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
    have hσk : |σ / κ| ≤ 1 := by
      rw [abs_div, hσabs, abs_of_pos hκ]
      exact (div_le_one hκ).2 (by linarith)
    have he2 : 0 < ε / 2 := half_pos hε
    have hD0 : |ε / 2 * (σ / κ)| ≤ ε / 2 := by
      rw [abs_mul, abs_of_pos he2]
      exact mul_le_of_le_one_right he2.le hσk
    have hXb : |X0 * (-(ε / 2)) - X1 * (ε / 2 * (σ / κ))| ≤ (|X0| + |X1|) * (ε / 2) := by
      calc _ ≤ |X0 * (-(ε / 2))| + |X1 * (ε / 2 * (σ / κ))| := abs_sub _ _
        _ ≤ |X0| * (ε / 2) + |X1| * (ε / 2) := by
            apply add_le_add
            · rw [abs_mul, abs_neg, abs_of_pos he2]
            · rw [abs_mul]
              exact mul_le_mul_of_nonneg_left hD0 (abs_nonneg _)
        _ = (|X0| + |X1|) * (ε / 2) := by ring
    have hYb : |Y0 * (-(ε / 2)) - Y1 * (ε / 2 * (σ / κ))| ≤ (|Y0| + |Y1|) * (ε / 2) := by
      calc _ ≤ |Y0 * (-(ε / 2))| + |Y1 * (ε / 2 * (σ / κ))| := abs_sub _ _
        _ ≤ |Y0| * (ε / 2) + |Y1| * (ε / 2) := by
            apply add_le_add
            · rw [abs_mul, abs_neg, abs_of_pos he2]
            · rw [abs_mul]
              exact mul_le_mul_of_nonneg_left hD0 (abs_nonneg _)
        _ = (|Y0| + |Y1|) * (ε / 2) := by ring
    have hLy : 0 ≤ |Y0| + |Y1| := add_nonneg (abs_nonneg _) (abs_nonneg _)
    have h5 : α * β * |X0 * Y1 - X1 * Y0| ≤
        α * |X0 * (-(ε / 2)) - X1 * (ε / 2 * (σ / κ))| +
          β * |Y0 * (-(ε / 2)) - Y1 * (ε / 2 * (σ / κ))| := by
      have e1 : |α * β * (X0 * Y1 - X1 * Y0)| = α * β * |X0 * Y1 - X1 * Y0| := by
        rw [abs_mul, abs_of_pos (mul_pos hα0 hβ0)]
      rw [key, abs_mul, abs_of_pos ht0] at e1
      have e2 : |α * (X0 * (-(ε / 2)) - X1 * (ε / 2 * (σ / κ))) -
          β * (Y0 * (-(ε / 2)) - Y1 * (ε / 2 * (σ / κ)))| ≤
          α * |X0 * (-(ε / 2)) - X1 * (ε / 2 * (σ / κ))| +
            β * |Y0 * (-(ε / 2)) - Y1 * (ε / 2 * (σ / κ))| := by
        calc _ ≤ |α * (X0 * (-(ε / 2)) - X1 * (ε / 2 * (σ / κ)))| +
              |β * (Y0 * (-(ε / 2)) - Y1 * (ε / 2 * (σ / κ)))| := abs_sub _ _
          _ = _ := by rw [abs_mul, abs_mul, abs_of_pos hα0, abs_of_pos hβ0]
      have e3 := mul_le_mul_of_nonneg_right ht1 (abs_nonneg (α * (X0 * (-(ε / 2)) -
        X1 * (ε / 2 * (σ / κ))) - β * (Y0 * (-(ε / 2)) - Y1 * (ε / 2 * (σ / κ)))))
      linarith
    have i1 : α * β * (4 * ε * ((|X0| + |X1|) + (|Y0| + |Y1|))) ≤
        α * β * |X0 * Y1 - X1 * Y0| := mul_le_mul_of_nonneg_left hb (by positivity)
    have i2 : α * (|X0| + |X1|) ≤ α * β * (|X0| + |X1|) := by
      nlinarith [mul_le_mul_of_nonneg_left hβ (mul_nonneg hα0.le hLx.le)]
    have i3 : β * (|Y0| + |Y1|) ≤ α * β * (|Y0| + |Y1|) := by
      nlinarith [mul_le_mul_of_nonneg_left hα (mul_nonneg hβ0.le hLy)]
    have j1 : 4 * ε * (α * (|X0| + |X1|) + β * (|Y0| + |Y1|)) ≤
        α * β * (4 * ε * ((|X0| + |X1|) + (|Y0| + |Y1|))) := by
      have := add_le_add i2 i3
      calc _ ≤ 4 * ε * (α * β * (|X0| + |X1|) + α * β * (|Y0| + |Y1|)) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := by ring
    have j2 := mul_le_mul_of_nonneg_left hXb hα0.le
    have j3 := mul_le_mul_of_nonneg_left hYb hβ0.le
    have j4 : 0 < ε * (α * (|X0| + |X1|)) := mul_pos hε (mul_pos hα0 hLx)
    have j5 : 0 ≤ ε * (β * (|Y0| + |Y1|)) := mul_nonneg hε.le (mul_nonneg hβ0.le hLy)
    nlinarith [j1, i1, h5, j2, j3, j4, j5]

/-- **A move of `poudelProgNC` is never collinear with two robots on rays beyond seen robots**
(the all-pairs shadow `shadowA` and the slope index of `destNCσ`). -/
theorem nc_cross (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (p : P) (O : Finset (P × Fin 3))
    (x y : P × Fin 3) (hx : x ∈ O) (hy : y ∈ O) (hxp : x.1 ≠ p) (hyp : y.1 ≠ p)
    (α β : ℝ) (hα : 1 ≤ α) (hβ : 1 ≤ β) (hne : p + α • (x.1 - p) ≠ p + β • (y.1 - p))
    (q : P) (hq : q ∈ segment ℝ p (GeometryNC.destNCσ σ p O)) (hqp : q ≠ p) :
    ((p + α • (x.1 - p)) 0 - q 0) * ((p + β • (y.1 - p)) 1 - q 1) -
      ((p + α • (x.1 - p)) 1 - q 1) * ((p + β • (y.1 - p)) 0 - q 0) ≠ 0 := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hq
  have ht0 : 0 < t := by
    rcases ht.lt_or_eq with h | h
    · exact h
    · exfalso
      apply hqp
      rw [← h, zero_smul, add_zero, show s = 1 by linarith, one_smul]
  have htle : t ≤ 1 := by linarith
  obtain rfl : s = 1 - t := by linarith
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, GeometryNC.nc_dest0,
    GeometryNC.nc_dest1]
  intro h
  refine cross_core (x.1 0 - p 0) (x.1 1 - p 1) (y.1 0 - p 0) (y.1 1 - p 1) α β t (epsNC p O) σ
    ((GeometryNC.slopeIdxNCσ σ p O : ℝ) + 1) hα hβ ht0 htle (GeometryNC.epsNC_pos p O)
    (by positivity) (by linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ (GeometryNC.slopeIdxNCσ σ p O : ℝ))])
    hσ ?_ ?_ (GeometryNC.nc_l1_pos_of_ne hxp) ?_ ?_
  · intro e
    exact GeometryNC.nc_slope σ hσ p O x hx hxp (by linear_combination e)
  · intro hC
    have hmem : (x, y) ∈ ProgramNC.allPairs p O := by
      unfold ProgramNC.allPairs
      rw [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hx, hy⟩, hC⟩
    have hL : 0 < Program.l1At p x.1 + Program.l1At p y.1 :=
      add_pos (GeometryNC.nc_l1_pos_of_ne hxp) (GeometryNC.nc_l1_pos_of_ne hyp)
    have hsh : ProgramNC.shadowA p O ≤
        |Program.crossAt p x.1 y.1| / (Program.l1At p x.1 + Program.l1At p y.1) := by
      unfold ProgramNC.shadowA
      rw [dite_eq_left ⟨_, hmem⟩]
      exact Finset.inf'_le
        (fun z : (P × Fin 3) × (P × Fin 3) =>
          |Program.crossAt p z.1.1 z.2.1| / (Program.l1At p z.1.1 + Program.l1At p z.2.1))
        hmem
    have hsh' := (le_div_iff₀ hL).1 hsh
    have hεs := GeometryNC.nc_eps_le_sh p O
    have hfin : 4 * epsNC p O * (Program.l1At p x.1 + Program.l1At p y.1) ≤
        |Program.crossAt p x.1 y.1| := by
      nlinarith [mul_le_mul_of_nonneg_right (show 4 * epsNC p O ≤ ProgramNC.shadowA p O by linarith)
        hL.le]
    exact hfin
  · rintro ⟨e0, e1⟩
    apply hne
    apply Geometry.g_ext
    · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      linarith
    · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      linarith
  · linear_combination h

/-- Positions are injective at every time. -/
theorem injt_of {k : ℕ} {inst : PlaneInstance k} (r : RunNC k inst)
    (hsafe : ∀ t, NoCollisionOn Finset.univ (r.posAt t)) (s : ℕ) :
    Function.Injective (r.posAt s) := by
  intro x y hxy
  by_contra h
  have hs := hsafe s
  unfold NoCollisionOn at hs
  exact hs x (Finset.mem_univ _) y (Finset.mem_univ _) h hxy

/-- Robots of a lower start line are strictly below those of a higher one. -/
theorem pa_height {k : ℕ} (inst : PlaneInstance k) (r : RunNC k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmittedNC inst r d) (hstep : StepRule r) (t : ℕ)
    (i j : Fin k) (h : inst.start j 1 < inst.start i 1) : r.posAt t j 1 < r.posAt t i 1 := by
  have hjb := SafetyNC.nc_below inst r d hadm hstep t j
  by_cases hne : r.posAt t i = inst.start i
  · rw [hne]
    linarith
  · obtain ⟨s, hst, σ, hR, hq⟩ :=
      ((SafetyNC.nc_inv_all inst r d hadm hstep t) i).1.resolve_left hne
    have hjs := SafetyNC.nc_below inst r d hadm hstep s j
    have h1 := (SafetyNC.nc_strip r hR hq hne).2 j (by linarith)
    have h2 := SafetyNC.nc_mono_le inst r d hadm hstep hst.le j
    linarith

/-- A robot off its start is strictly below its start line. -/
theorem moved_below {k : ℕ} (inst : PlaneInstance k) (r : RunNC k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmittedNC inst r d) (hstep : StepRule r) (t : ℕ) (i : Fin k)
    (hne : r.posAt t i ≠ inst.start i) : r.posAt t i 1 < inst.start i 1 := by
  obtain ⟨s, -, σ, hR, hq⟩ := ((SafetyNC.nc_inv_all inst r d hadm hstep t) i).1.resolve_left hne
  exact (SafetyNC.nc_strip r hR hq hne).1

/-- The side of a move, with a sign `ρ`: a line robot on the side `ρ` makes the mover go to `-ρ`. -/
theorem side_rho {k : ℕ} {inst : PlaneInstance k} (r : RunNC k inst) {s : ℕ} {σ : ℝ} {i : Fin k}
    (hR : SafetyNC.NcRec r s σ i) (l : Fin k) (ρ : ℝ) (hρ : ρ = 1 ∨ ρ = -1)
    (hl1 : r.posAt s l 1 = inst.start i 1) (hl0 : 0 < ρ * (r.posAt s l 0 - inst.start i 0)) :
    σ = -ρ := by
  rcases hρ with rfl | rfl
  · linarith [SafetyNC.nc_side_right r hR l hl1 (by linarith)]
  · linarith [SafetyNC.nc_side_left r hR l hl1 (by linarith)]

/-- Two robots of the line on both sides: not an endpoint. -/
theorem not_endpoint_of {k : ℕ} (cf : Fin k → P × Fin 3) (i j l : Fin k)
    (hj1 : (cf j).1 1 = (cf i).1 1) (hl1 : (cf l).1 1 = (cf i).1 1)
    (hj0 : (cf j).1 0 < (cf i).1 0) (hl0 : (cf i).1 0 < (cf l).1 0) :
    ¬ Program.endpoint (cf i).1 (SafetySight.gview cf i) := by
  obtain ⟨m, hmi, hsee, hm1, hm0⟩ :=
    SafetySight.exists_seen_line_left (fun l => (cf l).1) i j hj1 hj0
  obtain ⟨n, hni, hsee', hn1, hn0⟩ :=
    SafetySight.exists_seen_line_right (fun l => (cf l).1) i l hl1 hl0
  have hm0' : (cf m).1 0 < (cf i).1 0 := hm0
  have hn0' : (cf i).1 0 < (cf n).1 0 := hn0
  intro he
  apply he
  refine ⟨⟨cf m, ?_⟩, ⟨cf n, ?_⟩⟩
  · rw [Finset.mem_filter]
    refine ⟨?_, hm0'⟩
    unfold Program.lineL
    rw [Finset.mem_filter]
    refine ⟨(SafetySight.mem_gview cf i (cf m)).2 ⟨m, Or.inr ⟨hmi, hsee⟩, rfl⟩, hm1, ?_⟩
    intro h
    have := congrArg (fun z : P => z 0) h
    simp only at this
    linarith
  · rw [Finset.mem_filter]
    refine ⟨?_, hn0'⟩
    unfold Program.lineL
    rw [Finset.mem_filter]
    refine ⟨(SafetySight.mem_gview cf i (cf n)).2 ⟨n, Or.inr ⟨hni, hsee'⟩, rfl⟩, hn1, ?_⟩
    intro h
    have := congrArg (fun z : P => z 0) h
    simp only at this
    linarith

/-- Not an endpoint, with a sign `ρ`. -/
theorem not_endpoint_rho {k : ℕ} (cf : Fin k → P × Fin 3) (i j l : Fin k) (p : P)
    (hp : (cf i).1 = p) (ρ : ℝ) (hρ : ρ = 1 ∨ ρ = -1)
    (hj1 : (cf j).1 1 = p 1) (hl1 : (cf l).1 1 = p 1)
    (hj : 0 < ρ * ((cf j).1 0 - p 0)) (hl : ρ * ((cf l).1 0 - p 0) < 0) :
    ¬ Program.endpoint p (SafetySight.gview cf i) := by
  subst hp
  rcases hρ with rfl | rfl
  · exact not_endpoint_of cf i l j hl1 hj1 (by linarith) (by linarith)
  · exact not_endpoint_of cf i j l hj1 hl1 (by linarith) (by linarith)

/-- Every robot lies on a ray from a robot at its start through a robot in its sight. -/
theorem ray_of {k : ℕ} (inst : PlaneInstance k) (r : RunNC k inst)
    (hinjt : ∀ s, Function.Injective (r.posAt s)) (s : ℕ) (i : Fin k)
    (hps : r.posAt s i = inst.start i) (l : Fin k) (hl : l ≠ i) :
    ∃ x ∈ SafetySight.gview (SafetyNC.ncC r s) i,
      x.1 ≠ inst.start i ∧ ∃ α : ℝ, 1 ≤ α ∧
        r.posAt s l = inst.start i + α • (x.1 - inst.start i) := by
  obtain ⟨m, hmb, hsee, -, α, hα, heq⟩ :=
    SeenRayNC.seen_ray (fun l => r.posAt s l) (hinjt s) i l hl
  refine ⟨SafetyNC.ncC r s m, (SafetySight.mem_gview _ i _).2 ⟨m, Or.inr ⟨hmb, hsee⟩, rfl⟩,
    ?_, α, hα, ?_⟩
  · show r.posAt s m ≠ inst.start i
    rw [← hps]
    exact fun h => hmb (hinjt s h)
  · show r.posAt s l = inst.start i + α • (r.posAt s m - inst.start i)
    rw [← hps]
    exact heq

/-- **Lemma 5.1 on one line** ([Poudel2021FaultTolerant] p. 131): an `Off`, unblocked robot `v`
of the start line of `c` never looks while `c` is off its start and not `Final`.  A robot `c` in
transit seen South would block `v`; a robot `w` hiding it is a moved `Final` robot of the line,
strictly between `c` and `v` (endpoint rule and outward moves), which decided while `c` was
already off its start: the same situation at an earlier time (strong induction). -/
theorem hidden_transit {k : ℕ} (inst : PlaneInstance k) (hinj : Function.Injective inst.start)
    (r : RunNC k inst) (d : PlaneEventCrash r) (hadm : RunAdmittedNC inst r d)
    (hstep : StepRule r) (hsafe : ∀ t, NoCollisionOn Finset.univ (r.posAt t)) (c : Fin k) :
    ∀ τ v, colAt r τ v = Program.cOff →
      ¬ Program.blocked (inst.start v) (SafetySight.gview (SafetyNC.ncC r τ) v) →
      inst.start v 1 = inst.start c 1 → v ≠ c → r.posAt τ c ≠ inst.start c →
      colAt r τ c ≠ Program.cFinal → False := by
  have hinjt := injt_of r hsafe
  intro τ
  induction τ using Nat.strong_induction_on with
  | _ τ IH =>
  intro v hvoff hvnb hv1 hvc hcm hcnf
  have hvpos : r.posAt τ v = inst.start v :=
    (SafetyNC.nf_off_all inst r d hadm hstep τ v hvoff).1
  obtain ⟨sc, hsc, σc, hRc, -, hqc⟩ := RecordNC.moved_record inst r d hadm hstep τ c hcm
  have hcs := SafetyNC.nc_strip r hRc hqc hcm
  have hvsc : r.posAt sc v = inst.start v :=
    (SafetyNC.nf_off_all inst r d hadm hstep sc v
      (po_off_before inst r d hadm hstep hsc.le hvoff)).1
  have hv0 : inst.start v 0 ≠ inst.start c 0 := fun h0 => hvc (hinj (Geometry.g_ext h0 hv1))
  obtain ⟨ρ, hρ, hρv⟩ : ∃ ρ : ℝ, (ρ = 1 ∨ ρ = -1) ∧
      0 < ρ * (inst.start v 0 - inst.start c 0) := by
    rcases lt_or_gt_of_ne hv0 with h | h
    · exact ⟨-1, Or.inr rfl, by linarith⟩
    · exact ⟨1, Or.inl rfl, by linarith⟩
  have hσc : σc = -ρ :=
    side_rho r hRc v ρ hρ (by rw [hvsc, hv1]) (by rw [hvsc]; exact hρv)
  have hside := GeometryNC.destNCσ_side σc hRc.1 _ _ _ hqc
  rw [hσc] at hside
  have hfin_of : ∀ m, m ≠ v →
      SafetyNC.ncC r τ m ∈ SafetySight.gview (SafetyNC.ncC r τ) v →
      r.posAt τ m 1 < inst.start v 1 → colAt r τ m = Program.cFinal := by
    intro m _ hs hm1
    by_contra hne
    apply hvnb
    refine ⟨SafetyNC.ncC r τ m, ?_, hne⟩
    unfold Program.southL
    rw [Finset.mem_filter]
    exact ⟨hs, hm1⟩
  obtain ⟨w, hwv, hsee, hor, -⟩ :=
    SeenRayNC.seen_ray (fun l => r.posAt τ l) (hinjt τ) v c hvc.symm
  have hwin : SafetyNC.ncC r τ w ∈ SafetySight.gview (SafetyNC.ncC r τ) v :=
    (SafetySight.mem_gview _ v _).2 ⟨w, Or.inr ⟨hwv, hsee⟩, rfl⟩
  by_cases hwc : w = c
  · rw [hwc] at hwin
    exact hcnf (hfin_of c hvc.symm hwin (by rw [hv1]; exact hcs.1))
  have hwseg0 : r.posAt τ w ∈ openSegment ℝ (r.posAt τ v) (r.posAt τ c) := hor.resolve_left hwc
  rw [hvpos] at hwseg0
  have hw1 := SafetySight.openSegment_coord_lt hwseg0 (i := 1) (by rw [hv1]; exact hcs.1)
  obtain ⟨θ, hθ0, hθ1, hθ⟩ := SafetySight.openSegment_coord hwseg0
  have hwsc1 : inst.start c 1 ≤ r.posAt sc w 1 := by
    by_contra hlt
    have h1 := hcs.2 w (lt_of_not_ge hlt)
    have h2 := SafetyNC.nc_mono_le inst r d hadm hstep hsc.le w
    linarith [hw1.1]
  have hwb := SafetyNC.nc_below inst r d hadm hstep sc w
  have hw_start1 : inst.start w 1 = inst.start c 1 := by
    rcases lt_trichotomy (inst.start w 1) (inst.start c 1) with h | h | h
    · linarith
    · exact h
    · exfalso
      have hwm : r.posAt τ w ≠ inst.start w := fun he => by
        rw [he] at hw1
        linarith [hw1.2]
      obtain ⟨s', hs', σ', hR', hnb', -⟩ := RecordNC.moved_record inst r d hadm hstep τ w hwm
      have hvF := LowerFinalNC.lower_final inst hinj r d hadm hstep hsafe s' w v hR'.2.2.2.1 hnb'
        (by linarith)
      have h2 := colour_mono inst r d hadm hstep hs'.le v
      rw [hvF, hvoff] at h2
      exact absurd (pf_final_max h2) (by decide)
  have hwsc : r.posAt sc w = inst.start w := by
    by_contra hne
    have := moved_below inst r d hadm hstep sc w hne
    linarith
  have hwm : r.posAt τ w ≠ inst.start w := fun he => by
    rw [he] at hw1
    linarith [hw1.2]
  obtain ⟨sw, hsw, σw, hRw, hnbw, hqw⟩ := RecordNC.moved_record inst r d hadm hstep τ w hwm
  have hw0c : inst.start w 0 ≠ inst.start c 0 := fun h0 => hwc (hinj (Geometry.g_ext h0 hw_start1))
  have hwv0 : inst.start w 0 ≠ inst.start v 0 :=
    fun h0 => hwv (hinj (Geometry.g_ext h0 (hw_start1.trans hv1.symm)))
  have hρne : ρ ≠ 0 := by rcases hρ with h | h <;> rw [h] <;> norm_num
  have hρneg : -ρ = 1 ∨ -ρ = -1 :=
    hρ.elim (fun h => Or.inr (by linarith)) (fun h => Or.inl (by linarith))
  have hρw : 0 < ρ * (inst.start w 0 - inst.start c 0) := by
    rcases lt_or_gt_of_ne (mul_ne_zero hρne (sub_ne_zero.2 hw0c)) with h | h
    · exfalso
      exact not_endpoint_rho (SafetyNC.ncC r sc) c v w (inst.start c) hRc.2.2.2.2 ρ hρ
        (show r.posAt sc v 1 = inst.start c 1 by rw [hvsc, hv1])
        (show r.posAt sc w 1 = inst.start c 1 by rw [hwsc, hw_start1])
        (show 0 < ρ * (r.posAt sc v 0 - inst.start c 0) by rw [hvsc]; exact hρv)
        (show ρ * (r.posAt sc w 0 - inst.start c 0) < 0 by rw [hwsc]; exact h) hRc.2.2.1
    · exact h
  have hvsw : r.posAt sw v = inst.start v :=
    (SafetyNC.nf_off_all inst r d hadm hstep sw v
      (po_off_before inst r d hadm hstep hsw.le hvoff)).1
  have hρwv : 0 < ρ * (inst.start v 0 - inst.start w 0) := by
    rcases lt_or_gt_of_ne (mul_ne_zero hρne (sub_ne_zero.2 hwv0.symm)) with h | h
    · exfalso
      have hσw : σw = -(-ρ) := side_rho r hRw v (-ρ) hρneg
        (by rw [hvsw, hv1, hw_start1]) (by rw [hvsw]; linarith)
      have hsw' := GeometryNC.destNCσ_side σw hRw.1 _ _ _ hqw
      rw [hσw] at hsw'
      have hθx := hθ 0
      have e : ρ * (inst.start v 0 - r.posAt τ w 0) =
          θ * (ρ * (inst.start v 0 - r.posAt τ c 0)) := by
        rw [hθx]
        ring
      have hpos : 0 < ρ * (inst.start v 0 - r.posAt τ c 0) := by linarith
      have := mul_pos hθ0 hpos
      linarith
    · exact h
  have hcsw : r.posAt sw c ≠ inst.start c := by
    intro hce
    exact not_endpoint_rho (SafetyNC.ncC r sw) w v c (inst.start w) hRw.2.2.2.2 ρ hρ
      (show r.posAt sw v 1 = inst.start w 1 by rw [hvsw, hv1, hw_start1])
      (show r.posAt sw c 1 = inst.start w 1 by rw [hce, hw_start1])
      (show 0 < ρ * (r.posAt sw v 0 - inst.start w 0) by rw [hvsw]; exact hρwv)
      (show ρ * (r.posAt sw c 0 - inst.start w 0) < 0 by rw [hce]; linarith) hRw.2.2.1
  have hcnf' : colAt r sw c ≠ Program.cFinal := fun h => hcnf (by
    have h2 := colour_mono inst r d hadm hstep hsw.le c
    rw [h] at h2
    exact pf_final_max h2)
  exact IH sw hsw w hRw.2.2.2.1 hnbw hw_start1 hwc hcsw hcnf'

/-- **Final visibility, one start-height case** (`poudelProgNC`). -/
theorem visible_pair_above {k : ℕ} (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (r : RunNC k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmittedNC inst r d) (hstep : StepRule r)
    (hsafe : ∀ t, NoCollisionOn Finset.univ (r.posAt t)) (t : ℕ)
    (hall : ∀ i, ∃ t' < t, r.HaltsAt t' i) (a b c : Fin k) (hab : a ≠ b) (hca : c ≠ a)
    (hcb : c ≠ b) (hac : inst.start a 1 < inst.start c 1)
    (hcb1 : inst.start c 1 = inst.start b 1) :
    r.posAt t c ∉ openSegment ℝ (r.posAt t a) (r.posAt t b) := by
  intro hmem
  have hinjt := injt_of r hsafe
  obtain ⟨θ, hθ0, hθ1, hθ⟩ := SafetySight.openSegment_coord hmem
  have hθx := hθ 0
  have hθy := hθ 1
  have hah : r.posAt t a 1 < r.posAt t c 1 := pa_height inst r d hadm hstep t c a hac
  have e1 : θ * (r.posAt t b 1 - r.posAt t a 1) = r.posAt t c 1 - r.posAt t a 1 := by
    linear_combination -hθy
  have hab1 : r.posAt t a 1 < r.posAt t b 1 := by
    by_contra hcon
    have : θ * (r.posAt t b 1 - r.posAt t a 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hθ0.le (by linarith)
    linarith
  have hfin_t : ∀ i, colAt r t i = Program.cFinal := fun i => by
    obtain ⟨ti, hti, hhi⟩ := hall i
    have h1 := halts_final inst r d hadm hstep hhi
    have h2 := colour_mono inst r d hadm hstep hti.le i
    rw [h1] at h2
    exact pf_final_max h2
  have hmovb : r.posAt t b ≠ inst.start b := fun hp => by
    have := FinalStartNC.final_at_start inst hinj r d hadm hstep t b (hfin_t b) hp a hab
    linarith
  have hmovc : r.posAt t c ≠ inst.start c := fun hp => by
    have := FinalStartNC.final_at_start inst hinj r d hadm hstep t c (hfin_t c) hp a hca.symm
    linarith
  obtain ⟨sb, hsbt, σb, hRb, hnbb, hqb⟩ := RecordNC.moved_record inst r d hadm hstep t b hmovb
  have hfa_b := LowerFinalNC.lower_final inst hinj r d hadm hstep hsafe sb b a hRb.2.2.2.1 hnbb
    (by rw [← hcb1]; exact hac)
  have hpa_b : r.posAt t a = r.posAt sb a := final_stays inst r d hadm hstep hsbt.le a hfa_b
  have hb1 : r.posAt t b 1 < inst.start b 1 := (SafetyNC.nc_strip r hRb hqb hmovb).1
  by_cases hcs : r.posAt sb c = inst.start c
  swap
  · -- `c` left its start before `b` looked: it is `Final` there (`hidden_transit`)
    have hcF : colAt r sb c = Program.cFinal := by
      by_contra h
      exact hidden_transit inst hinj r d hadm hstep hsafe c sb b hRb.2.2.2.1 hnbb hcb1.symm
        hcb.symm hcs h
    have hpc : r.posAt t c = r.posAt sb c := final_stays inst r d hadm hstep hsbt.le c hcF
    have hq' : r.posAt t b ∈ segment ℝ (inst.start b)
        (GeometryNC.destNCσ σb (inst.start b) (SafetySight.gview (SafetyNC.ncC r sb) b)) := hqb
    have key := GeometryNC.destNCσ_sees_all σb hRb.1 (inst.start b)
      (SafetySight.gview (SafetyNC.ncC r sb) b) {x | x = r.posAt sb a ∨ x = r.posAt sb c}
      (by
        rintro x (rfl | rfl)
        · exact ray_of inst r hinjt sb b hRb.2.2.2.2 a hab
        · exact ray_of inst r hinjt sb b hRb.2.2.2.2 c hcb)
      (r.posAt t b) hq' hmovb (r.posAt sb a) (Or.inl rfl) (r.posAt sb c) (Or.inr rfl)
      (fun h => hca (hinjt sb h))
    rw [hpa_b, hpc, openSegment_symm] at hmem
    exact key (openSegment_subset_segment ℝ _ _ hmem)
  -- `c` was at its start when `b` looked: both move outward, apart
  obtain ⟨sc, hsct, σc, hRc, hnbc, hqc⟩ := RecordNC.moved_record inst r d hadm hstep t c hmovc
  have hfa_c := LowerFinalNC.lower_final inst hinj r d hadm hstep hsafe sc c a hRc.2.2.2.1 hnbc hac
  have hpa_c : r.posAt t a = r.posAt sc a := final_stays inst r d hadm hstep hsct.le a hfa_c
  have hstripc := SafetyNC.nc_strip r hRc hqc hmovc
  have hbsc : r.posAt sc b = inst.start b := by
    by_contra hne
    have h1 := moved_below inst r d hadm hstep sc b hne
    have h2 := hstripc.2 b (by rw [hcb1]; exact h1)
    have h3 := SafetyNC.nc_mono_le inst r d hadm hstep hsct.le b
    have hbc : r.posAt t c 1 < r.posAt t b 1 := by
      have h4 : (1 - θ) * (r.posAt t a 1 - r.posAt t b 1) < 0 :=
        mul_neg_of_pos_of_neg (by linarith) (by linarith)
      have h5 : r.posAt t c 1 - r.posAt t b 1 = (1 - θ) * (r.posAt t a 1 - r.posAt t b 1) := by
        linear_combination hθy
      linarith
    linarith
  have hb0 : inst.start b 0 ≠ inst.start c 0 := fun h0 => hcb (hinj (Geometry.g_ext h0.symm hcb1))
  have hbc0 : inst.start b 0 - inst.start c 0 ≠ 0 := sub_ne_zero.2 hb0
  obtain ⟨ρ, hρ, hρb⟩ : ∃ ρ : ℝ, (ρ = 1 ∨ ρ = -1) ∧
      0 < ρ * (inst.start b 0 - inst.start c 0) := by
    rcases lt_or_gt_of_ne hb0 with h | h
    · exact ⟨-1, Or.inr rfl, by linarith⟩
    · exact ⟨1, Or.inl rfl, by linarith⟩
  have hρneg : -ρ = 1 ∨ -ρ = -1 :=
    hρ.elim (fun h => Or.inr (by linarith)) (fun h => Or.inl (by linarith))
  have hσc : σc = -ρ :=
    side_rho r hRc b ρ hρ (by rw [hbsc]; exact hcb1.symm) (by rw [hbsc]; exact hρb)
  have hσb : σb = -(-ρ) :=
    side_rho r hRb c (-ρ) hρneg (by rw [hcs]; exact hcb1) (by rw [hcs]; linarith)
  have hsc_side := GeometryNC.destNCσ_side σc hRc.1 _ _ _ hqc
  have hsb_side := GeometryNC.destNCσ_side σb hRb.1 _ _ _ hqb
  rw [hσc] at hsc_side
  rw [hσb] at hsb_side
  obtain ⟨x, hx, hxp, α, hα, hA⟩ := ray_of inst r hinjt sc c hRc.2.2.2.2 a hca.symm
  obtain ⟨y, hy, hyp, β0, hβ0, hB⟩ := ray_of inst r hinjt sc c hRc.2.2.2.2 b hcb.symm
  have hB0 := congrArg (fun z : P => z 0) hB
  have hB1 := congrArg (fun z : P => z 1) hB
  have hA1 := congrArg (fun z : P => z 1) hA
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at hB0 hB1 hA1
  rw [hbsc] at hB0 hB1
  -- the line through `a`, `c`, `b` meets the start line at `Z`
  have hba : 0 < r.posAt t b 1 - r.posAt t a 1 := by linarith
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = (inst.start c 1 - r.posAt t a 1) /
      (r.posAt t b 1 - r.posAt t a 1) := ⟨_, rfl⟩
  have hμ1 : 1 ≤ μ := by
    rw [hμ, one_le_div hba]
    linarith
  have hμe : μ * (r.posAt t b 1 - r.posAt t a 1) = inst.start c 1 - r.posAt t a 1 := by
    rw [hμ]
    exact div_mul_cancel₀ _ hba.ne'
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = r.posAt t a 0 + μ * (r.posAt t b 0 - r.posAt t a 0) := ⟨_, rfl⟩
  have hF4 : 0 < ρ * (r.posAt t b 0 - r.posAt t a 0) := by
    have e : ρ * (r.posAt t b 0 - r.posAt t c 0) =
        (1 - θ) * (ρ * (r.posAt t b 0 - r.posAt t a 0)) := by
      rw [hθx]
      ring
    have hpos : 0 < ρ * (r.posAt t b 0 - r.posAt t c 0) := by linarith
    by_contra hn
    have := mul_nonpos_of_nonneg_of_nonpos (by linarith : (0 : ℝ) ≤ 1 - θ) (not_lt.1 hn)
    linarith
  have hZb : 0 ≤ ρ * (Z - r.posAt t b 0) := by
    have e : ρ * (Z - r.posAt t b 0) = (μ - 1) * (ρ * (r.posAt t b 0 - r.posAt t a 0)) := by
      rw [hZ]
      ring
    rw [e]
    exact mul_nonneg (by linarith) hF4.le
  have hZc : ρ * (inst.start b 0 - inst.start c 0) ≤ ρ * (Z - inst.start c 0) := by linarith
  obtain ⟨lam, hlam⟩ : ∃ l : ℝ, l = (Z - inst.start c 0) / (inst.start b 0 - inst.start c 0) :=
    ⟨_, rfl⟩
  have hlam1 : 1 ≤ lam := by
    rw [hlam]
    rcases hρ with h | h
    · rw [h] at hρb hZc
      rw [one_le_div (by linarith)]
      linarith
    · rw [h] at hρb hZc
      rw [one_le_div_of_neg (by linarith)]
      linarith
  have hlame : lam * (inst.start b 0 - inst.start c 0) = Z - inst.start c 0 := by
    rw [hlam]
    exact div_mul_cancel₀ _ hbc0
  have hy1 : β0 * (y.1 1 - inst.start c 1) = 0 := by linarith
  have hy0 : β0 * (y.1 0 - inst.start c 0) = inst.start b 0 - inst.start c 0 := by linarith
  have hne : inst.start c + α • (x.1 - inst.start c) ≠
      inst.start c + (lam * β0) • (y.1 - inst.start c) := by
    intro h
    have h1 := congrArg (fun z : P => z 1) h
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at h1
    have h2 : lam * β0 * (y.1 1 - inst.start c 1) = 0 := by rw [mul_assoc, hy1, mul_zero]
    have hac_s : r.posAt sc a 1 < inst.start c 1 :=
      lt_of_le_of_lt (SafetyNC.nc_below inst r d hadm hstep sc a) hac
    linarith
  have hqc' : r.posAt t c ∈ segment ℝ (inst.start c)
      (GeometryNC.destNCσ σc (inst.start c) (SafetySight.gview (SafetyNC.ncC r sc) c)) := hqc
  have hcross := nc_cross σc hRc.1 (inst.start c) (SafetySight.gview (SafetyNC.ncC r sc) c) x y
    hx hy hxp hyp α (lam * β0) hα (one_le_mul_of_one_le_of_one_le hlam1 hβ0) hne
    (r.posAt t c) hqc' hmovc
  apply hcross
  rw [← hA, ← hpa_c]
  have hz0 : (inst.start c + (lam * β0) • (y.1 - inst.start c)) 0 = Z := by
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    calc _ = inst.start c 0 + lam * (β0 * (y.1 0 - inst.start c 0)) := by ring
      _ = Z := by rw [hy0, hlame]; ring
  have hz1 : (inst.start c + (lam * β0) • (y.1 - inst.start c)) 1 =
      r.posAt t a 1 + μ * (r.posAt t b 1 - r.posAt t a 1) := by
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    calc _ = inst.start c 1 + lam * (β0 * (y.1 1 - inst.start c 1)) := by ring
      _ = _ := by rw [hy1, hμe]; ring
  rw [hz0, hz1]
  exact coll0 _ _ _ _ _ _ _ _ θ μ hθx hθy hZ rfl

end MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.VisiblePairAboveNC
