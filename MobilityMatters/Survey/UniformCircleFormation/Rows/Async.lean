module

public import MobilityMatters.Survey.UniformCircleFormation.Models.Async
public import MobilityMatters.Survey.UniformCircleFormation.Models.Assumptions.Async
public import MobilityMatters.Formalization.Claims.UniformCircleFormation.Async
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Assemble.Plane.ComposeFacts
public import MobilityMatters.Survey.UniformCircleFormation.AsyncUniformSolver

@[expose] public section

/-!
# Uniform circle formation, variant `async`: the generated rows

Model: `model_async` (ASYNC, oblivious, frames = none, non-rigid `δ = 1`, multiplicity none,
transparent, no faults, distinct starts, team `n ≥ 3`).  Audit: hub task #321 (accepted,
commit `1517f103`), rows R1, R2, R4 FAITHFUL.

| source | Lean name | status |
|---|---|---|
| [Flocchini2017Uniform] Thm 6.1 (p.76) | `obligation_Flocchini2017Uniform_async_0` | PROVED |
| [Mamino2016Square] Thm 8 (p.6) | `obligation_Mamino2016Square_async_1` | PROVED (existence of a program; the cautious moves as printed are NOT STATED) |
| survey record [colours] | `obligation_optimal_colours_async` | PROVED; the lower half is trivial (`0 ≤` colours) |

Every row is derived here from one lemma, `AsyncUniformSolver.async_uniform_solver`: one program
without colours that solves every team `n ≥ 3` (Flocchini for `n ≠ 4`, Mamino for `n = 4`,
combined by the snapshot size).  The bridges restrict that claim to the rows' team classes; the
inhabitation guard uses the instances `lineWorld 5` and `lineWorld 4` (robots on `(i, 0)`).

Differences from the papers' algorithms: for `n = 4` the rule is our own repaired program, since
the paper leaves the critical points of its cautious moves open (see `AsyncSquare`); for `n > 5` it
is Algorithm UCF with one extra guard, `FinishOverride` (see `AsyncCircleAlgorithm`).

Declared deviations of the audit the proof relies on: delta = 1 is the rescaling reading (task 254);
the goal measures rounds, not epochs, and only `finite` time bounds are read; R4's combined
program needs collision-freedom of all its solvers (Flocchini p.59, proof of Lemma 5.3.4), which
`AsyncTriangle`, `AsyncSquare`, `AsyncFive` and `AsyncMany` prove with the goal.  The adversary may
re-choose each robot's similarity frame at every Look.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.RowsAsync

open MobilityMatters.Formalization MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformSolver (async_uniform_solver)

/-- Restricting a met class to an inhabited subclass. -/
theorem meetsOn_mono {M : Model} {S T : M.World → Prop} {c b t : Bound M.World} {alg : M.Algo}
    (hST : ∀ w, S w → T w) (hex : ∃ w, S w) (h : MeetsOn M T c b t alg) :
    MeetsOn M S c b t alg :=
  ⟨hex, h.2.1.mono hST, h.2.2.1.mono hST, h.2.2.2.1.mono hST,
    fun w hw => h.2.2.2.2 w (hST w hw)⟩

/-- The instance of `k` robots on the points `(i, 0)`: distinct, so well-formed for `k ≥ 3`. -/
noncomputable def lineWorld (k : ℕ) (hk : 3 ≤ k) : model_async.World :=
  ⟨⟨k, ⟨fun i => !₂[(i : ℝ), 0], 0⟩⟩, hk, trivial, by
    intro i j hij
    have h := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) hij
    simp at h
    exact Fin.ext (by exact_mod_cast h)⟩

theorem lineWorld_team (k : ℕ) (hk : 3 ≤ k) : model_async.team (lineWorld k hk) = k := rfl

/-- Every program admits every instance of the generated model. -/
theorem admits_all (alg : model_async.Algo) (w : model_async.World) : model_async.admits alg w :=
  Compose.composeT_admits parts_async rfl alg w

/-- From the claim on every team `≥ 3` to a claim on an inhabited subclass of teams. -/
theorem claim_of_sub (a : Bound model_async.World)
    (hsub : ∀ C w k, a.teamIn C w k → 3 ≤ k) (w₀ : model_async.World)
    (h₀ : ∀ C, a.teamIn C w₀ (model_async.team w₀))
    (h : ClaimT model_async (Bound.atLeast (fun _ => 3)) (Bound.atMost (fun _ => 0))
      .finite .finite) :
    ClaimT model_async a (Bound.atMost (fun _ => 0)) .finite .finite := by
  obtain ⟨alg, C, hm⟩ := h
  exact ⟨alg, C, meetsOn_mono (fun w hw => ⟨hw.1, hsub C w _ hw.2⟩)
    ⟨w₀, admits_all alg w₀, h₀ C⟩ hm⟩

theorem obligation_Flocchini2017Uniform_async_0 :
    Claims.uniform_circle_formation.obligation_Flocchini2017Uniform_async_0 model_async
      model_async_assumptions := by
  refine claim_of_sub _ (fun C w k hk => ?_) (lineWorld 5 (by norm_num)) (fun C => ?_)
    async_uniform_solver
  · change (if model_async.team w = 4 then 5 else 3) ≤ k at hk
    split_ifs at hk <;> omega
  · change (if model_async.team (lineWorld 5 _) = 4 then 5 else 3) ≤ model_async.team (lineWorld 5 _)
    rw [lineWorld_team]
    norm_num

theorem obligation_Mamino2016Square_async_1 :
    Claims.uniform_circle_formation.obligation_Mamino2016Square_async_1 model_async
      model_async_assumptions := by
  refine claim_of_sub _ (fun C w k hk => ?_) (lineWorld 4 (by norm_num)) (fun C => ?_)
    async_uniform_solver
  · change k = 4 at hk
    omega
  · rfl

theorem obligation_optimal_colours_async :
    Claims.uniform_circle_formation.obligation_optimal_colours_async model_async
      model_async_assumptions :=
  ⟨async_uniform_solver, fun _ _ ⟨w, hw⟩ _ => ⟨w, hw, Nat.zero_le _⟩⟩

end MobilityMatters.Survey.UniformCircleFormation.RowsAsync
