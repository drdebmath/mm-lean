module

public import MobilityMatters.Formalization.Bound.UniformCircleFormation.OpaqueLights
public import MobilityMatters.Assemble.Plane.EventRunExists
public import MobilityMatters.Survey.UniformCircleFormation.Goal

@[expose] public section

/-!
# Uniform circle formation, opaque robots with lights, ASYNC: the outstanding rows (hub task #937)

Contract and route: notes on #937 (24-27 Nov 2026), coordinator ruling of 26 Nov and re-brief of
27 Nov: row 12 (`lb_Feletti2024Optimal_opaque_lights_0`) is authoritative now through the admitted
ASYNC event run of hub task #372. The rows that rest on [Feletti2024Optimal] Theorem 1 (p. 20) are
not proved here. Since 22 Dec 2026 the model `model_opaque_lights` fixes the frame of each robot for
the whole run (`framePersistence := .perRun`, hub task #1407), as the papers do.

| Source | Lean name (first row: a theorem of this file, stating `Claims.uniform_circle_formation.<row>_at_model`; the others: generated obligations, not stated here) | Status |
|---|---|---|
| survey lower bound [Feletti2024Optimal], `time`: "trivial: at least one epoch" | `obligation_lb_Feletti2024Optimal_opaque_lights_0_discharged` | PROVED |
| [Feletti2024Optimal] Thm 1 p. 20 (O(1) epochs, O(1) colours, ASYNC) | `obligation_Feletti2024Optimal_opaque_lights_3` | NOT PROVED HERE (needs the solver of the source) |
| [Feletti2023Schedulers] p. 23, O(n) epochs | `obligation_Feletti2023Schedulers_opaque_lights_0` | NOT PROVED HERE (follows from row 3 by `Reductions.opaque_constant_implies_linear`) |
| [Feletti2023Log] p. 1/p. 15, O(log n) epochs | `obligation_Feletti2023Log_opaque_lights_1` | NOT PROVED HERE (from row 3 by `opaque_constant_implies_logarithmic`) |
| [Pattanayak2024TimeColor] Thm 1 + Cor 2 p. 11 | `obligation_Pattanayak2024TimeColor_opaque_lights_2` | NOT PROVED HERE (from row 3 by `opaque_constant_implies_tradeoff_row`) |
| survey optimality, `colours` | `obligation_optimal_colours_opaque_lights` | NOT PROVED HERE (is row 3) |
| survey optimality, `time` | `obligation_optimal_time_opaque_lights` | NOT PROVED HERE (row 3 and the lower bound proved here) |

**The lower bound.** The row says: every algorithm that solves every admitted instance with a team
of at least three has an admitted instance with a team of at least three on which its time is
unbounded or at least one epoch. The witness is three robots on a line, at `0`, `vE` and `2 vE`
(`w3`, distinct start points as the model requires). No point is equidistant from the three, so
they are not the vertices of a regular triangle (`not_isRegularPolygon_startPts`). The engine's
admitted event run of every program from every start (`exists_admitted_eventRun`, #372) is at that
start at time `0`, so the time bound of `0` epochs fails (`key`), and the least bound is at least
one or does not exist (`leastBound_pos`). The solver hypothesis is not used: the bound holds for
every program, as the survey's "trivial" says. Without #372 the row would be vacuous (no admitted
run), which is why it waited for it (audit #322, PE6).
-/

namespace MobilityMatters.Survey.UniformCircleFormation.Rows.OpaqueLightsRemaining

open MobilityMatters.Formalization
open MobilityMatters.Plane
open MobilityMatters.Specs
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Compose
open MobilityMatters.Survey.UniformCircleFormation.Models

noncomputable section

/-- The unit vector of the first axis. -/
def vE : P := !₂[1, 0]

/-- The unit vector `vE` has squared Euclidean norm `1`: `‖vE‖ ^ 2 = 1`. -/
theorem vE_norm_sq : ‖vE‖ ^ 2 = 1 := by
  unfold vE
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [Fin.sum_univ_two]
  norm_num

/-- The unit vector `vE` is not the zero vector, since a zero `vE` would have norm `0` and contradict `vE_norm_sq`. -/
theorem vE_ne : vE ≠ 0 := by
  intro h
  have h2 := vE_norm_sq
  rw [h, norm_zero] at h2
  norm_num at h2

/-- The start: three robots at `0`, `vE`, `2 vE`, on a line. -/
def startPts : Fin 3 → P := fun i => ((i : ℕ) : ℝ) • vE

/-- The start points `0`, `vE`, `2 vE` are pairwise distinct (`startPts` is injective), because `vE ≠ 0` (`vE_ne`) and the natural-number casts are injective. This is the distinct-start-points condition of the model. -/
theorem startPts_injective : Function.Injective startPts :=
  fun _ _ h => Fin.ext (Nat.cast_injective (smul_left_injective ℝ vE_ne h))

/-- Every vertex of a regular polygon is at distance `r` from its centre. -/
theorem norm_ngonVertex_sub_sq {n : ℕ} (o : P) (r θ : ℝ) (i : Fin n) :
    ‖ngonVertex o r θ i - o‖ ^ 2 = r ^ 2 := by
  rw [ngonVertex, add_sub_cancel_left, EuclideanSpace.real_norm_sq_eq]
  simp only [Fin.sum_univ_two]
  have hcs := Real.cos_sq_add_sin_sq (θ + 2 * Real.pi * i / n)
  norm_num
  nlinarith [hcs]

/-- **Three robots on a line are not a regular triangle**: no point is equidistant from
`0`, `vE` and `2 vE`. -/
theorem not_isRegularPolygon_startPts : ¬ IsRegularPolygon startPts := by
  rintro ⟨o, r, θ, σ, -, hv⟩
  have hd : ∀ j : Fin 3, ‖startPts j - o‖ ^ 2 = r ^ 2 := fun j => by
    have h := hv (σ.symm j)
    rw [Equiv.apply_symm_apply] at h
    rw [h]
    exact norm_ngonVertex_sub_sq o r θ _
  have e0 : startPts 0 = 0 := by simp [startPts]
  have e1 : startPts 1 = vE := by simp [startPts]
  have e2 : startPts 2 = (2 : ℝ) • vE := by
    simp only [startPts]
    norm_num
  have h0 := hd 0
  have h1 := hd 1
  have h2 := hd 2
  rw [e0, zero_sub, norm_neg] at h0
  rw [e1, norm_sub_sq_real] at h1
  rw [e2, norm_sub_sq_real, real_inner_smul_left, norm_smul] at h2
  have hv2 := vE_norm_sq
  have h22 : ‖(2 : ℝ)‖ = 2 := by norm_num
  rw [h22, mul_pow] at h2
  nlinarith

/-- The admitted world: three robots on a line. -/
def w3 : model_opaque_lights.World :=
  ⟨⟨3, ⟨startPts, 0⟩⟩, (show (3 : ℕ) ≤ 3 from le_rfl), trivial, startPts_injective⟩

/-- **No program has finished at time `0` on the three robots on a line**: the bound of `0`
epochs fails on an admitted event run (hub task #372, `exists_admitted_eventRun`). -/
theorem key (prog : PlaneProgram axes_opaque_lights 3) :
    ¬ (parts_opaque_lights.events axes_opaque_lights).timeBound 3 prog w3.1 0 := by
  intro hb
  obtain ⟨r, d, hadm, -⟩ := exists_admitted_eventRun parts_opaque_lights
    (PlaneInstance.initialConf axes_opaque_lights (prog.at w3.1.2.pattern) rfl w3.1.2)
  have hg := hb rfl r d hadm 0 (le_refl 0)
  have hreg : IsRegularPolygon (r.posAt 0) := hg.1
  have hpos : r.posAt 0 = startPts := by
    funext q
    change (r.c₀ q).1.1 = _
    rw [hadm.1]
    rfl
  rw [hpos] at hreg
  exact not_isRegularPolygon_startPts hreg

/-- `leastBound B ≥ 1` when the bound `0` fails. -/
theorem leastBound_pos {B : ℕ → Prop} (h0 : ¬ B 0) :
    ¬ (∃ m, B m) ∨ 1 ≤ leastBound B := by
  classical
  by_cases hex : ∃ m, B m
  · right
    unfold leastBound
    simp only [hex, ↓reduceDIte]
    exact Nat.one_le_iff_ne_zero.mpr (fun h => h0 ((Nat.find_eq_zero hex).mp h))
  · exact Or.inl hex

/-- On an allowed team the uniform run is the program of that team. -/
theorem uniformRun_ok {axes : PlaneAxes} {goal : PlaneGoal} (R : Readings axes)
    (hidle : R.AdmitsIdle goal) (u : UniformAlgo R goal) (k : ℕ) (hk : TeamOk goal.team k) :
    uniformRun axes goal R hidle u () k = ⟨k, u.1.run k, u.2 k hk⟩ := by
  unfold uniformRun
  exact dite_eq_left_of_eq_true (eq_true hk)

/-- **Survey lower bound [Feletti2024Optimal], measure `time`** ("trivial: at least one
epoch") at the variant's model. -/
theorem obligation_lb_Feletti2024Optimal_opaque_lights_0_discharged :
    Claims.uniform_circle_formation.obligation_lb_Feletti2024Optimal_opaque_lights_0_at_model := by
  intro alg _
  have hok : TeamOk goal_opaque_lights.team 3 := (show (3 : ℕ) ≤ 3 from le_rfl)
  have hev : (parts_opaque_lights.readings axes_opaque_lights goal_opaque_lights).events :=
    ⟨rfl, rfl⟩
  have hrun := uniformRun_ok (parts_opaque_lights.readings axes_opaque_lights goal_opaque_lights)
    (parts_opaque_lights.admitsIdle axes_opaque_lights goal_opaque_lights rfl) alg 3 hok
  refine ⟨w3, ?_, ?_, ?_⟩
  · change (modelOf axes_opaque_lights goal_opaque_lights
      (parts_opaque_lights.readings axes_opaque_lights goal_opaque_lights)).admits
      (uniformRun axes_opaque_lights goal_opaque_lights
        (parts_opaque_lights.readings axes_opaque_lights goal_opaque_lights)
        (parts_opaque_lights.admitsIdle axes_opaque_lights goal_opaque_lights rfl)
        alg () 3) w3
    rw [hrun]
    rfl
  · rw [model_opaque_lights_teamAt]
    exact le_refl 3
  · change ¬ (modelOf axes_opaque_lights goal_opaque_lights
      (parts_opaque_lights.readings axes_opaque_lights goal_opaque_lights)).timeBounded
      (uniformRun axes_opaque_lights goal_opaque_lights
        (parts_opaque_lights.readings axes_opaque_lights goal_opaque_lights)
        (parts_opaque_lights.admitsIdle axes_opaque_lights goal_opaque_lights rfl)
        alg () 3) w3 ∨
      1 ≤ (modelOf axes_opaque_lights goal_opaque_lights
      (parts_opaque_lights.readings axes_opaque_lights goal_opaque_lights)).time
      (uniformRun axes_opaque_lights goal_opaque_lights
        (parts_opaque_lights.readings axes_opaque_lights goal_opaque_lights)
        (parts_opaque_lights.admitsIdle axes_opaque_lights goal_opaque_lights rfl)
        alg () 3) w3
    rw [hrun]
    change ¬ (if (parts_opaque_lights.readings axes_opaque_lights goal_opaque_lights).events then
        ∃ m, (parts_opaque_lights.events axes_opaque_lights).timeBound 3 (alg.1.run 3) w3.1 m
      else ∃ m, TimeBound (parts_opaque_lights.readings axes_opaque_lights goal_opaque_lights)
        (alg.1.run 3) w3.1 m) ∨
      1 ≤ (if (parts_opaque_lights.readings axes_opaque_lights goal_opaque_lights).events then
        leastBound ((parts_opaque_lights.events axes_opaque_lights).timeBound 3
          (alg.1.run 3) w3.1)
      else leastBound (TimeBound (parts_opaque_lights.readings axes_opaque_lights
        goal_opaque_lights) (alg.1.run 3) w3.1))
    rw [ite_eq_left_of_eq_true _ _ (eq_true hev), ite_eq_left_of_eq_true _ _ (eq_true hev)]
    exact leastBound_pos (key (alg.1.run 3))

end

end MobilityMatters.Survey.UniformCircleFormation.Rows.OpaqueLightsRemaining
