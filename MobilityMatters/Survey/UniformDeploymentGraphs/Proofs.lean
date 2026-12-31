module

public import MobilityMatters.Survey.UniformDeploymentGraphs.Impossibility
public import MobilityMatters.Survey.UniformDeploymentGraphs.Solver
public import MobilityMatters.Survey.UniformDeploymentGraphs.DynamicSolver
public import MobilityMatters.Survey.UniformDeploymentGraphs.DynamicSolverN
public import MobilityMatters.Survey.UniformDeploymentGraphs.MovesRows
public import MobilityMatters.Survey.UniformDeploymentGraphs.LogDeploy.Rows
public import MobilityMatters.Survey.UniformDeploymentGraphs.Models.Common
public import MobilityMatters.Survey.UniformDeploymentGraphs.Models.DynamicRingAlmost
public import MobilityMatters.Survey.UniformDeploymentGraphs.Models.DynamicRingExact
public import MobilityMatters.Survey.UniformDeploymentGraphs.Models.StaticRing
public import MobilityMatters.Survey.UniformDeploymentGraphs.Models.Assumptions.DynamicRingAlmost
public import MobilityMatters.Survey.UniformDeploymentGraphs.Models.Assumptions.DynamicRingExact

@[expose] public section

/-!
# Proofs of obligations of the family `uniform-deployment-graphs`

The models are the generated `Models.model_<variant> := assemble axes_<variant> familyGoal`
(`Survey/UniformDeploymentGraphs/Models.lean`, `Assemble/UniformDeployment.lean`). The
arguments are stated over `assemble ax g` for every axes value `ax` with the variant's relevant
values (the theorems `…_assembled`), and the last section applies them to the generated models.

What is proved:

* **Static rings** (`static-ring`): `Solver.solver` solves uniform deployment on every static
  ring, directed or not, under every fair schedule, within `2n + 1` rounds and with at most
  `3 k log₂ n + 3` bits (`static_claim_assembled`): the claim of [Shibata2018Uniform] with
  memory `O(k log n)` and time `O(n)`. The time lower bound `Ω(n)` holds for every algorithm
  and every variant (`needsOmegaTime_size_assembled`: three agents on adjacent nodes; two of
  them must end `⌊n/3⌋` apart), and it is **not vacuous** on static rings, where `solver`
  meets the goal on every instance. Together: the time of `static-ring` is `Θ(n)`.
* **Dynamic rings, all agents** (`dynamic-ring-exact`): no algorithm solves uniform deployment
  (`question_dynamic_exact_assembled`): [Shibata2022Almost], Theorem 1, from the instance with
  `n = 4`, `k = 2` and agents on two adjacent nodes (`Impossibility.exact_impossible`, which
  holds for every `k ∣ n`, `2 ≤ k < n` and every start that is not uniform). The same
  `Question` is false on static rings (`solver`), so it is not a consequence of the model's
  shape.
* **Dynamic rings, all agents but one** (`dynamic-ring-almost`): `DynamicSolver.dyn` solves
  almost uniform deployment on every synchronous 1-interval connected ring, with at most
  `13 k log₂ n + 13` bits and within `6n + 2 + n ⌈log₂ k⌉` rounds (`dyn_claim_assembled`), with
  the model's `n` and `k`. Theorem 4 of [Shibata2022Almost] gives its agents only `n`: its rows
  are proved over `model_dynamic_ring_almost_knows_n` with `DynamicSolverN.dynN`, which learns
  `k` and uses at most `13 k log₂ n + 14` bits in the same time (`dynN_claimT_assembled`).
  Theorem 5 (agents that know only `k`) is stated over `model_dynamic_ring_almost_knows_k` and
  not proved. The `Ω(n)` time bound is **not vacuous** on this variant (`dyn`).
* **Static rings with `O(log n)` bits** (10 Nov 2026): rows `static_ring_1` and
  `static_ring_1_moves` are stated over the event model `model_static_ring_fifo` (the source's
  FIFO links, serialised actions and local messages) and proved with `LogDeploy.logDeploy`
  (`Survey/UniformDeploymentGraphs/LogDeploy/`): `O(log n)` bits, `O(n log k)` rounds,
  `O(kn)` moves, under every fair schedule.
-/

namespace MobilityMatters.Survey.UniformDeploymentGraphs.Proofs

open MobilityMatters.Formalization
open MobilityMatters.Assemble.UniformDeployment
open MobilityMatters.Survey.UniformDeploymentGraphs.Solver
open MobilityMatters.Survey.UniformDeploymentGraphs.Impossibility
open MobilityMatters.Survey.UniformDeploymentGraphs.Models
open MobilityMatters.Survey.UniformDeploymentGraphs.DynamicSolver
open MobilityMatters.Survey.UniformDeploymentGraphs.DynamicSolverN

/-! ## Over the assembled models -/

/-- **The static claim**: `solver`, with memory `O(k log n)` and time at most `C f + C` whenever
`2n + 1 ≤ 3 f + 3` on the instances. -/
theorem static_claim_assembled (ax : UDAxes) (hst : ax.dynamics = .static) (g : UDGoal)
    (f : UInstance → ℕ) (hf : ∀ w, InstanceOk w → 2 * w.n + 1 ≤ 3 * f w + 3) :
    Claim (assemble ax g) .finite .finite (.bigO fun w => w.k * Nat.log2 w.n) (.bigO f) := by
  classical
  refine ⟨solver, trivial, trivial, ⟨3, fun w => ?_⟩, ⟨⟨3, fun w => ?_⟩, fun w hw =>
    ⟨_, solver_timeBound ax hst w hw⟩⟩, ⟨lbInstance 0, lbInstance_ok 0⟩,
    fun w hw => solver_solves ax hst w hw⟩
  · show (if InstanceOk w then Nat.clog 2 (solver.states w.n w.k) else 0) ≤ _
    split_ifs with hw
    · exact solver_bits_le _ _ hw.1 hw.2.1
    · omega
  · show (if InstanceOk w then instanceTime ax solver w else 0) ≤ _
    split_ifs with hw
    · exact (solver_instanceTime_le ax hst w hw).trans (hf w hw)
    · omega

/-- **Ω(n) time**, for every algorithm, in every variant. -/
theorem needsOmegaTime_size_assembled (ax : UDAxes) (g : UDGoal) :
    NeedsOmegaTime (assemble ax g) (fun w => w.n) := by
  classical
  intro alg _
  refine ⟨9, by norm_num, fun N => ⟨lbInstance N, lbInstance_ok N, ?_, ?_⟩⟩
  · show N ≤ N + 3; omega
  · by_cases hb : ∃ T, TimeBound ax alg (lbInstance N) T
    · right
      show N + 3 ≤ 9 * (if InstanceOk (lbInstance N) then
        instanceTime ax alg (lbInstance N) else 0) + 9
      rw [if_pos (lbInstance_ok N)]
      unfold instanceTime
      rw [dif_pos hb]
      exact time_lower ax alg N _ (Nat.find_spec hb)
    · left; exact hb

/-- The instance of the impossibility: two agents on adjacent nodes of a ring of four. -/
abbrev w4 : UInstance := ⟨4, 2, fun i => ((i.val : ℕ) : ZMod 4)⟩

theorem w4_ok : InstanceOk w4 := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)

theorem w4_not_uniform : ¬ Deployed .exact w4.start := by
  rintro ⟨-, -, hU⟩
  have h0 : (0 : ZMod 4) ∈ Finset.univ.image w4.start :=
    Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
  have h1 : (0 : ZMod 4) + ((1 : ℕ) : ZMod 4) ∈ Finset.univ.image w4.start :=
    Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩
  exact (hU 0 h0).1 1 le_rfl (by decide) h1

/-- **No algorithm solves uniform deployment on 1-interval connected rings**
([Shibata2022Almost], Theorem 1). -/
theorem question_dynamic_exact_assembled (ax : UDAxes) (hdyn : ax.dynamics = .oneInterval)
    (hgoal : ax.goal = .exact) (g : UDGoal) :
    Question (assemble ax g) .finite .finite .finite .finite := by
  rintro ⟨alg, -, -, -, -, -, hsol⟩
  exact exact_impossible ax hdyn hgoal alg w4 (by decide) (by decide) (by decide)
    w4_not_uniform (hsol w4 w4_ok)

/-- The same `Question` is **false** on static rings: the impossibility comes from the
dynamics, not from the shape of the model. -/
theorem not_question_static (ax : UDAxes) (hst : ax.dynamics = .static) (g : UDGoal) :
    ¬ Question (assemble ax g) .finite .finite .finite .finite := by
  intro hq
  apply hq
  exact ⟨solver, trivial, trivial, trivial, trivial, ⟨lbInstance 0, lbInstance_ok 0⟩,
    fun w hw => solver_solves ax hst w hw⟩

/-! ## Over the generated models -/

/-- **[Shibata2018Uniform]**, memory `O(k log n)`, time `O(n)`, over the generated model. -/
theorem obligation_Shibata2018Uniform_static_ring_0 :
    Claims.uniform_deployment_graphs.obligation_Shibata2018Uniform_static_ring_0
      model_static_ring model_static_ring_assumptions :=
  Claim.claimT_finite (fun _ _ => rfl)
    (static_claim_assembled axes_static_ring rfl _ (fun w => w.n) (fun w _ => by omega))

/-- **The moves of [Shibata2018Uniform]**, `O(kn)`, over the generated model read on its moves
(6 Nov 2026, the move measure of the model): every agent of `solver` traverses at most
`2n + 1` edges (`MovesRows.solver_moveBound`), so `k (2n + 1)` in all. -/
theorem obligation_Shibata2018Uniform_static_ring_0_moves :
    Claims.uniform_deployment_graphs.obligation_Shibata2018Uniform_static_ring_0_moves
      model_static_ring model_static_ring_assumptions :=
  MovesRows.static_moves_claimT axes_static_ring rfl _

/-- **Ω(n) time on static rings**, over the generated model; not vacuous
(`obligation_Shibata2018Uniform_static_ring_0`). -/
theorem obligation_lb_Shibata2018Uniform_static_ring_1 :
    Claims.uniform_deployment_graphs.obligation_lb_Shibata2018Uniform_static_ring_1
      model_static_ring model_static_ring_assumptions :=
  NeedsOmegaTimeT.of_size (fun N => ⟨N, fun _ h => h⟩)
    (needsOmegaTime_size_assembled axes_static_ring _)

/-- **[Shibata2018Uniform] §3.2, memory `O(log n)`, time `O(n log k)`** (10 Nov 2026), over the
generated **event model** `model_static_ring_fifo` (FIFO links, one atomic action at a time,
local messages: the source's model, §2.1; `Assemble/UniformDeploymentAsync.lean`): the
algorithm `LogDeploy.logDeploy` (Algorithms 2–3 with a barrier circuit and targets in the
leaders' messages), `≤ 25 log₂ n + 25` bits, `≤ 5 n log₂ k + 5` rounds under every fair
schedule (`LogDeploy.row_static_ring_1`). -/
theorem obligation_Shibata2018Uniform_static_ring_1 :
    Claims.uniform_deployment_graphs.obligation_Shibata2018Uniform_static_ring_1
      model_static_ring_fifo model_static_ring_fifo_assumptions :=
  LogDeploy.row_static_ring_1

/-- **[Shibata2018Uniform] §3.2, the moves**: `O(log n)` bits and at most `4kn` departures under
every fair schedule, over the event model read on its moves
(`LogDeploy.row_static_ring_1_moves`). -/
theorem obligation_Shibata2018Uniform_static_ring_1_moves :
    Claims.uniform_deployment_graphs.obligation_Shibata2018Uniform_static_ring_1_moves
      model_static_ring_fifo model_static_ring_fifo_assumptions :=
  LogDeploy.row_static_ring_1_moves

/-- **The time of `static-ring` is `Θ(n)`**, over the generated model. -/
theorem obligation_optimal_time_static_ring :
    Claims.uniform_deployment_graphs.obligation_optimal_time_static_ring
      model_static_ring model_static_ring_assumptions :=
  ⟨obligation_Shibata2018Uniform_static_ring_0, obligation_lb_Shibata2018Uniform_static_ring_1⟩

/-- **Theorem 1 of [Shibata2022Almost]**, for the memory row, over the generated model. -/
theorem obligation_optimal_memory_dynamic_ring_exact :
    Claims.uniform_deployment_graphs.obligation_optimal_memory_dynamic_ring_exact
      model_dynamic_ring_exact model_dynamic_ring_exact_assumptions :=
  (QuestionT_finite_iff_Question _).2
    (question_dynamic_exact_assembled axes_dynamic_ring_exact rfl rfl _)

/-- **Theorem 1 of [Shibata2022Almost]**, for the moves row, over the generated model read on
its moves (6 Nov 2026): the bounds are all `finite`, so the move measure is not read, and the
impossibility is the one of the memory and time rows. -/
theorem obligation_optimal_moves_dynamic_ring_exact :
    Claims.uniform_deployment_graphs.obligation_optimal_moves_dynamic_ring_exact
      model_dynamic_ring_exact model_dynamic_ring_exact_assumptions :=
  (QuestionT_finite_iff_Question model_dynamic_ring_exact.onMoves).2
    (question_dynamic_exact_assembled axes_dynamic_ring_exact rfl rfl familyGoal)

/-- **Theorem 1 of [Shibata2022Almost]**, for the time row, over the generated model. -/
theorem obligation_optimal_time_dynamic_ring_exact :
    Claims.uniform_deployment_graphs.obligation_optimal_time_dynamic_ring_exact
      model_dynamic_ring_exact model_dynamic_ring_exact_assumptions :=
  (QuestionT_finite_iff_Question _).2
    (question_dynamic_exact_assembled axes_dynamic_ring_exact rfl rfl _)

/-- **Theorem 4 of [Shibata2022Almost]**: memory `O(k log n)`, time `O(n log k)`, on
synchronous 1-interval connected rings, for agents that **know only `n`**, over the generated
model `model_dynamic_ring_almost_knows_n` (`DynamicSolverN.dynN`, which learns `k` at the end of
its selection phase; the memory is the bits used). -/
theorem obligation_Shibata2022Almost_dynamic_ring_almost_0 :
    Claims.uniform_deployment_graphs.obligation_Shibata2022Almost_dynamic_ring_almost_0
      model_dynamic_ring_almost_knows_n model_dynamic_ring_almost_knows_n_assumptions :=
  dynN_claimT_assembled axes_dynamic_ring_almost rfl rfl rfl _ (fun w => w.n * Nat.log2 w.k)
    (fun _ _ _ => le_rfl)

/-- **Theorem 4 of [Shibata2022Almost], moves**: `O(kn)` moves (at most `11 k n + 11` edge
traversals in every run, `MoveCertificate.dynN_moves_bound`) and `O(k log n)` bits, for agents
that know only `n`, over the generated model read on its moves (6 Nov 2026). -/
theorem obligation_Shibata2022Almost_dynamic_ring_almost_0_moves :
    Claims.uniform_deployment_graphs.obligation_Shibata2022Almost_dynamic_ring_almost_0_moves
      model_dynamic_ring_almost_knows_n model_dynamic_ring_almost_knows_n_assumptions :=
  MovesRows.dynN_moves_claimT axes_dynamic_ring_almost rfl rfl rfl _

/-! ### The same bounds for agents that know both `n` and `k`

These are **not** the survey's rows 12–15: the model of the variant gives its agents both `n`
and `k`, and Theorem 5's agents know only `k` (its model is `model_dynamic_ring_almost_knows_k`,
where rows 14–15 are stated and not proved). They are kept as facts about the variant's own
model. -/

/-- `dyn` (agents knowing `n` and `k`): memory `O(k log n)`, time `O(n log k)`. -/
theorem dynamic_ring_almost_0_knowing_both :
    Claims.uniform_deployment_graphs.obligation_Shibata2022Almost_dynamic_ring_almost_0
      model_dynamic_ring_almost model_dynamic_ring_almost_assumptions :=
  Claim.claimT_finite (fun _ _ => rfl)
    (dyn_claim_assembled axes_dynamic_ring_almost rfl rfl rfl _ (fun w => w.n * Nat.log2 w.k)
      (fun _ _ => le_rfl))

/-- `dyn` (agents knowing `n` and `k`): time `O(n²)`, the bound of Theorem 5, whose agents know
only `k`. -/
theorem dynamic_ring_almost_1_knowing_both :
    Claims.uniform_deployment_graphs.obligation_Shibata2022Almost_dynamic_ring_almost_1
      model_dynamic_ring_almost model_dynamic_ring_almost_assumptions :=
  Claim.claimT_finite (fun _ _ => rfl)
    (dyn_claim_assembled axes_dynamic_ring_almost rfl rfl rfl _ (fun w => w.n ^ 2)
      (fun w hw => by rw [sq]; exact Nat.mul_le_mul_left _ ((log2_le_self' _).trans hw.2.2.1)))

/-- **Ω(n) time for almost uniform deployment** ([Shibata2022Almost], Theorem 2), over the
generated model. **Not vacuous**: `DynamicSolver.dyn` meets the goal on every instance of this
model (`obligation_Shibata2022Almost_dynamic_ring_almost_0`). -/
theorem obligation_lb_Shibata2022Almost_dynamic_ring_almost_1 :
    Claims.uniform_deployment_graphs.obligation_lb_Shibata2022Almost_dynamic_ring_almost_1
      model_dynamic_ring_almost model_dynamic_ring_almost_assumptions :=
  NeedsOmegaTimeT.of_size (fun N => ⟨N, fun _ h => h⟩)
    (needsOmegaTime_size_assembled axes_dynamic_ring_almost _)

/-- The non-vacuity witness of the lower bound: an algorithm that solves every admitted
instance of the model. -/
theorem dynamic_ring_almost_solvable :
    ∃ alg, ∀ w, model_dynamic_ring_almost.admits alg w → model_dynamic_ring_almost.Solves alg w :=
  ⟨dyn, fun w hw => dyn_solves axes_dynamic_ring_almost rfl rfl rfl w hw⟩

end MobilityMatters.Survey.UniformDeploymentGraphs.Proofs
