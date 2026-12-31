module

public import MobilityMatters.Formalization.Bound.UniformCircleFormation.OpaqueLightsFsync
public import MobilityMatters.Survey.UniformCircleFormation.Rows.OpaqueLightsFsync.Solver
public import MobilityMatters.Survey.UniformCircleFormation.Shared.NgonDist
public import MobilityMatters.Assemble.Plane.HomeExecFrames

@[expose] public section

/-!
# Uniform circle formation, opaque robots with lights, FSYNC: three rows (hub task #6102)

| Source | Lean name (each states `Claims.uniform_circle_formation.<row>_at_model`) | Status |
|---|---|---|
| [Feletti2023Schedulers] pp. 3 and 23 (prose, no numbered theorem): O(1) colours, constant time | `obligation_Feletti2023Schedulers_opaque_lights_fsync_1_discharged` | PROVED (deviations D1-D3; the row's O(1) bounds, not the "three cycles" of the paper's own part, and by the solver of #1884, not by the paper's algorithm) |
| survey optimality, `colours` (constant order; upper half only, as the row is stated) | `obligation_optimal_colours_opaque_lights_fsync_discharged` | PROVED (deviations D1-D3) |
| survey optimality, `time` ("Constant"): the O(1) claim, and at least one round on some instance of every solver | `obligation_optimal_time_opaque_lights_fsync_discharged` | PROVED (deviations D1-D3) |

**Where the upper bounds come from.** All three rows contain the claim
`ClaimT model_opaque_lights_fsync (atLeast 3) (bigO 1) finite (bigO 1)` (`constant_claim`).  It
follows from the solver core `OpaqueLightsFsync.Solver.constant_solver_exists` (hub task #1884,
[Feletti2018Opaque] with the Complete Visibility phase of [Sharma2016Complete]): one team-free
program with at most `K` colours and at most `C` rounds on every admitted instance with a team of
at least three.

**The lower bound** (`time_pos`).  The witness is three robots on a line, at `(0,0)`, `(1,0)` and
`(2,0)`.  No point is equidistant from the three, so they are not the vertices of a regular triangle
(`not_isRegularPolygon_linePts`).  Every program has an admitted FSYNC run from this start
(`Compose.exists_fsyncExec_frames`, all robots active in every round), and at time `0` this run is
at the start, so the time bound of `0` rounds fails.  The bound holds for every program; the
hypothesis that the program is a solver is not used.

**Declared deviations of the model** (audit #322).  D1: frames are re-chosen at every activation (the
papers fix one frame per robot), so the upper bounds are proved in a stronger model.  D2: the goal
does not ask for collision-freedom, which the papers also prove.  D3: teams of at least three.

**Not formalised here.**  The "three cycles" of [Feletti2023Schedulers] p. 23 for the paper's own
part; the exact minimum number of colours (open, not part of the row).

**Import closure.**  118 files (the solver of #1884 alone is 112), allow-listed at 122 on
22 Dec 2026 by coordinator ruling on #6102, as for `OpaqueLightsFsyncRemaining` (#938).
-/

namespace MobilityMatters.Survey.UniformCircleFormation.RowsOpaqueLightsFsync

open MobilityMatters.Formalization
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Compose
open MobilityMatters.Survey.UniformCircleFormation.Models

noncomputable section

/-! ## The upper half -/

/-- **O(1) colours and O(1) rounds** for every team of at least three, from the solver core
(#1884). -/
theorem constant_claim :
    ClaimT model_opaque_lights_fsync (Bound.atLeast (fun _ => 3)) (Bound.bigO (fun _ => 1))
      Bound.finite (Bound.bigO (fun _ => 1)) := by
  obtain ⟨u, K, C, hsolve, w₀, hw₀, ht₀⟩ := OpaqueLightsFsync.Solver.constant_solver_exists
  refine ⟨u, 0, ⟨⟨w₀, hw₀, ht₀⟩, ⟨K, fun w hw => ?_⟩, trivial, ⟨⟨C, fun w hw => ?_⟩,
    fun w hw => (hsolve w hw.1 hw.2).2.1⟩, fun w hw => (hsolve w hw.1 hw.2).2.2.2⟩⟩
  · have := (hsolve w hw.1 hw.2).1
    show model_opaque_lights_fsync.coloursAt u w ≤ K * 1 + K
    omega
  · have := (hsolve w hw.1 hw.2).2.2.1
    show model_opaque_lights_fsync.time u w ≤ C * 1 + C
    omega

/-- **[Feletti2023Schedulers] pp. 3 and 23** at the variant's model: O(1) colours and O(1) rounds. -/
theorem obligation_Feletti2023Schedulers_opaque_lights_fsync_1_discharged :
    Claims.uniform_circle_formation.obligation_Feletti2023Schedulers_opaque_lights_fsync_1_at_model :=
  constant_claim

/-- **Survey optimality, measure `colours`**, at the variant's model: constantly many colours in
constantly many rounds. -/
theorem obligation_optimal_colours_opaque_lights_fsync_discharged :
    Claims.uniform_circle_formation.obligation_optimal_colours_opaque_lights_fsync_at_model :=
  constant_claim

/-! ## The lower half of the time row -/

/-- The start: three robots on a line, at `(0,0)`, `(1,0)` and `(2,0)`. -/
def linePts : Fin 3 → P := fun i => !₂[((i : ℕ) : ℝ), 0]

/-- The three start points are distinct. -/
theorem linePts_injective : Function.Injective linePts := fun i j h => by
  have h0 := congrArg (fun p : P => p 0) h
  simp only [linePts, PiLp.toLp_apply, Matrix.cons_val_zero] at h0
  exact Fin.ext (Nat.cast_injective h0)

/-- **Three robots on a line are not a regular triangle**: no point is equidistant from them. -/
theorem not_isRegularPolygon_linePts : ¬ IsRegularPolygon linePts := by
  rintro ⟨o, r, θ, σ, hr, hv⟩
  have hd : ∀ j : Fin 3, (((j : ℕ) : ℝ) - o 0) ^ 2 + (0 - o 1) ^ 2 = r ^ 2 := fun j => by
    have h := dist_ngonVertex_centre o (θ := θ) hr (σ.symm j)
    rw [← hv (σ.symm j), Equiv.apply_symm_apply] at h
    rw [← h, EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
    simp [Fin.sum_univ_two, linePts, Real.dist_eq, sq_abs]
  have h0 := hd 0
  have h1 := hd 1
  have h2 := hd 2
  norm_num at h0 h1 h2
  nlinarith

/-- The admitted instance: three robots on a line. -/
def lineWorld : model_opaque_lights_fsync.World :=
  ⟨⟨3, ⟨linePts, 0⟩⟩, (show (3 : ℕ) ≤ 3 from le_rfl), trivial, linePts_injective⟩

/-- **No program has finished at time `0` on three robots on a line**: the bound of `0` rounds
fails on the FSYNC run with every robot active in every round. -/
theorem not_timeBound_zero (prog : PlaneProgram axes_opaque_lights_fsync 3) :
    ¬ TimeBound (parts_opaque_lights_fsync.readings axes_opaque_lights_fsync
      goal_opaque_lights_fsync) prog lineWorld.1 0 := by
  intro hb
  obtain ⟨e, h0, hs, hf⟩ := exists_fsyncExec_frames parts_opaque_lights_fsync
    axes_opaque_lights_fsync goal_opaque_lights_fsync (prog.at lineWorld.1.2.pattern)
    (PlaneInstance.initialConf axes_opaque_lights_fsync (prog.at lineWorld.1.2.pattern) rfl
      lineWorld.1.2)
  have hfin := hb rfl e.toRun ⟨h0, hs, hf, e.noFaults⟩ 0 (le_refl 0)
  have hreg : IsRegularPolygon (fun i => (e.conf 0 i).1.1) := hfin.1
  rw [h0] at hreg
  exact not_isRegularPolygon_linePts hreg

/-- **At least one round**: every program has an admitted instance with a team of at least three
on which its time is unbounded or at least one round. -/
theorem time_pos (alg : model_opaque_lights_fsync.Algo) :
    ∃ w, model_opaque_lights_fsync.admits alg w ∧ 3 ≤ model_opaque_lights_fsync.teamAt alg w ∧
      (¬ model_opaque_lights_fsync.timeBounded alg w ∨ 1 ≤ model_opaque_lights_fsync.time alg w) := by
  classical
  let R := parts_opaque_lights_fsync.readings axes_opaque_lights_fsync goal_opaque_lights_fsync
  have hok : TeamOk goal_opaque_lights_fsync.team 3 := (show (3 : ℕ) ≤ 3 from le_rfl)
  have hev : ¬ R.events := fun h => absurd h.1 (by
    change ¬ (PlaneScheduler.fsync = .async); decide)
  have hrun : uniformRun axes_opaque_lights_fsync goal_opaque_lights_fsync R
      (parts_opaque_lights_fsync.admitsIdle axes_opaque_lights_fsync goal_opaque_lights_fsync rfl)
      alg () 3 = ⟨3, alg.1.run 3, alg.2 3 hok⟩ := by
    unfold uniformRun
    exact dite_eq_left hok
  let M := modelOf axes_opaque_lights_fsync goal_opaque_lights_fsync R
  refine ⟨lineWorld, ?_, le_refl 3, ?_⟩
  · change M.admits (uniformRun _ _ R _ alg () 3) lineWorld
    rw [hrun]
    rfl
  · change ¬ M.timeBounded (uniformRun _ _ R _ alg () 3) lineWorld ∨
      1 ≤ M.time (uniformRun _ _ R _ alg () 3) lineWorld
    rw [hrun]
    change ¬ (if R.events then ∃ m, R.ev.timeBound 3 (alg.1.run 3) lineWorld.1 m
        else ∃ m, TimeBound R (alg.1.run 3) lineWorld.1 m) ∨
      1 ≤ (if R.events then leastBound (R.ev.timeBound 3 (alg.1.run 3) lineWorld.1)
        else leastBound (TimeBound R (alg.1.run 3) lineWorld.1))
    rw [ite_eq_right hev, ite_eq_right hev]
    by_cases hex : ∃ m, TimeBound R (alg.1.run 3) lineWorld.1 m
    · right
      unfold leastBound
      rw [dite_eq_left hex]
      exact Nat.one_le_iff_ne_zero.mpr fun h =>
        not_timeBound_zero (alg.1.run 3) ((Nat.find_eq_zero hex).mp h)
    · exact Or.inl hex

/-- **Survey optimality, measure `time`**, at the variant's model: a constant number of rounds
suffices, and every solver needs at least one round on some admitted instance. -/
theorem obligation_optimal_time_opaque_lights_fsync_discharged :
    Claims.uniform_circle_formation.obligation_optimal_time_opaque_lights_fsync_at_model :=
  ⟨constant_claim, fun alg _ => time_pos alg⟩

end

end MobilityMatters.Survey.UniformCircleFormation.RowsOpaqueLightsFsync
