module

public import MobilityMatters.Survey.UniformCircleFormation.Models.Assumptions.Ssync
public import MobilityMatters.Formalization.Bound.UniformCircleFormation.Ssync
public import MobilityMatters.Assemble.Plane.ComposeFacts
public import MobilityMatters.Survey.UniformCircleFormation.SsyncFromAsync
public import MobilityMatters.Survey.UniformCircleFormation.AsyncUniformSolver

@[expose] public section

/-!
# Uniform circle formation, variant `ssync`: the generated rows

Model: `model_ssync` (SSYNC, oblivious, frames = none, non-rigid `δ = 1`, multiplicity none,
transparent, no faults, distinct starts, team `n ≥ 3`).  Audit: hub task #323 (accepted;
coordinator ruling of 23 Nov 2026 restating the Dieudonné row on Theorem 16's team class).

| source | Lean name | status |
|---|---|---|
| [Dieudonne2008Circle] Thm 16 (p.10): `n ≥ 3`, `n ∉ {4, 6, 8}` | `obligation_Dieudonne2008Circle_ssync_0_discharged` (`…_at_model`) | PROVED (from `async_uniform_solver`, #721, and `ssync_claim_of_async`, #1716) |
| survey record [colours] (no lights, every `n ≥ 3`) | `obligation_optimal_colours_ssync_discharged` (`…_at_model`) | PROVED from the same two lemmas; lower half trivial (`0 ≤ colours`) |

Both rows come from one colourless program for every team `n ≥ 3`: the ASYNC program of
[Flocchini2017Uniform] Thm 6.1 (p.76) for `n ≠ 4` and [Mamino2016Square] Thm 8 (p.6) for `n = 4`
(`AsyncUniformSolver.async_uniform_solver`), transferred to SSYNC because every fair SSYNC round
execution is a fair ASYNC event run (`SsyncFromAsync.ssync_claim_of_async`).  The Dieudonné row is
therefore proved through a stronger algorithm than Dieudonné's own; its statement (the team class of
Theorem 16) is the generated one, unchanged.  The inhabitation guard uses the instance
`lineWorld 5` (five robots on the points `(i, 0)`).  Time: `finite` only, as in the source.
Import closure: dominated by the proof of `async_uniform_solver` (as for `Rows/Async.lean`).
-/

namespace MobilityMatters.Survey.UniformCircleFormation.RowsSsync

open MobilityMatters.Formalization MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.SsyncFromAsync (ssync_claim_of_async)
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformSolver (async_uniform_solver)

/-- The instance of `k` robots on the points `(i, 0)`: distinct, so well-formed for `k ≥ 3`. -/
noncomputable def lineWorld (k : ℕ) (hk : 3 ≤ k) : model_ssync.World :=
  ⟨⟨k, ⟨fun i => !₂[(i : ℝ), 0], 0⟩⟩, hk, trivial, by
    intro i j hij
    have h := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) hij
    simp at h
    exact Fin.ext (by exact_mod_cast h)⟩

/-- Every program admits every instance of the generated model. -/
theorem admits_all (alg : model_ssync.Algo) (w : model_ssync.World) : model_ssync.admits alg w :=
  Compose.composeT_admits parts_ssync rfl alg w

/-- One colourless SSYNC program for every team `n ≥ 3`. -/
theorem ssync_uniform_solver :
    ClaimT model_ssync (Bound.atLeast (fun _ => 3)) (Bound.atMost (fun _ => 0)) .finite .finite :=
  ssync_claim_of_async async_uniform_solver

/-- **[Dieudonne2008Circle] Theorem 16** at the variant's model: one program without colours forms
the uniform circle in finite time for every team `n ≥ 3` with `n ∉ {4, 6, 8}`. -/
theorem obligation_Dieudonne2008Circle_ssync_0_discharged :
    Claims.uniform_circle_formation.obligation_Dieudonne2008Circle_ssync_0_at_model := by
  obtain ⟨alg, C, hm⟩ := ssync_uniform_solver
  refine ⟨alg, C, ⟨lineWorld 5 (by norm_num), ⟨admits_all _ _, ?_⟩, ?_⟩,
    hm.2.1.mono (fun w hw => hw.1), hm.2.2.1.mono (fun w hw => hw.1),
    hm.2.2.2.1.mono (fun w hw => hw.1), fun w hw => hm.2.2.2.2 w hw.1⟩
  · change 3 ≤ 5; norm_num
  · change (5 ≠ 4 ∧ 5 ≠ 6 ∧ 5 ≠ 8); omega

/-- **The colour complexity of the variant is 0** on every team `n ≥ 3`. -/
theorem obligation_optimal_colours_ssync_discharged :
    Claims.uniform_circle_formation.obligation_optimal_colours_ssync_at_model :=
  ⟨ssync_uniform_solver, fun _ _ ⟨w, hw⟩ _ => ⟨w, hw, Nat.zero_le _⟩⟩

end MobilityMatters.Survey.UniformCircleFormation.RowsSsync
