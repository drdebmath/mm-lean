module

public import MobilityMatters.Survey.OnlineExploration.EstimateModels

@[expose] public section

/-!
# The model of the variant `estimates` of the family `online-exploration`

GENERATED FILE, by `scripts/generate_models.py` (`online_exploration_variant_models`, hub task 830).

The family `online-exploration` has no assembler; this variant is **routed** to the native model
`model_estimates_vartheta` of `Survey/OnlineExploration/EstimateModels.lean` (task #60), built on
the engine `Assemble/WeightEstimates.lean` ([Gehnen2025Graph], Definition 2, PDF p.3).

Reading of the survey's record (`problems/exploration/online-exploration.json#/variants/5`;
direction = undirected, dynamics = static, knowledge = estimates, node-ids = labelled):

* **World / admissible starts**: a GEEWE instance: a known connected simple graph on the labelled
  nodes `Fin n`, an announced interval `[ℓ(e), u(e)]`, `0 < ℓ(e) ≤ u(e)`, on every edge, a start
  `s` and an end `t ≠ s` ("we will assume that they are distinct", p.3), and true weights inside
  the intervals.  Every instance is admitted (`admits` is `True`).
* **Observations**: the known data, the walk so far and the weights of the edges with a visited
  endpoint (revealed on arrival, Definition 2); an unrevealed weight is not in the view.
* **Scheduler**: one robot, one move per step along an edge (sequential, deterministic).
* **Goal**: the walk has visited every node and stands at `t` (`Solves`).
* **Resource measures**: `cost` = the competitive ratio on the instance, travelled weight / offline
  optimum; `q` = `ϑ`, the largest `u(e)/ℓ(e)` (the paper's `α`); `time` = `⌈ratio⌉₊`;
  `bits = colours = 0` (unbounded memory, p.2; no memory row); `team = agents = 1`.
* **Unbounded computation** (the row's `assumes`): an algorithm is any function of the view, so the
  travelling-salesperson walk of Theorem 5 may be computed in advance.
* **Exclusions**: `s = t` is excluded by the source (p.3, quoted above).  Randomised algorithms
  are not in the model (the source's algorithms are deterministic).

| source | Lean | status |
|---|---|---|
| model, assumptions | `model_estimates`, `model_estimates_assumptions` | DEFINED, PROVED (`rfl`) |
| [Gehnen2025Graph] Thm 5 p.9 (ratio `ϑ`, row E1) | `obligation_Gehnen2025Graph_estimates_0_at_model` | bound to the model (`Iff.rfl`); row STATED ONLY (withheld: the engine's `precomputed` follows any covering walk, not the `ℓ`-shortest one) |
| [Gehnen2025Graph] Thm 3 p.7, Remark 4 p.9 (`min(ϑ, 2)`, row E2) | `obligation_lb_Gehnen2025Graph_estimates_0_at_model` | bound to the model (`Iff.rfl`); row STATED ONLY (withheld) |
| optimality `time` (gap) | none | NOT STATED (the survey records a gap: no proposition) |
| open question `(1+ϑ)/2` | none | NOT STATED (hub task 299, ruling E4: no model has the class) |
| an admitted world of every `ϑ ≥ 1` | `model_estimates_admitted_world` | PROVED |
| a solver and a failing algorithm | `model_estimates_solver_vs_failing` | PROVED |
| the hypotheses of E1 and E2 are satisfiable | `model_estimates_rows_nonvacuous` | PROVED |
-/

namespace MobilityMatters.Survey.OnlineExploration

open MobilityMatters.Formalization
open MobilityMatters.Assemble.WeightEstimates

/-- **The model of `online-exploration/estimates`**: routed to `model_estimates_vartheta`
(task #60). -/
noncomputable abbrev model_estimates : Model.WithReal "estimateRatio" := model_estimates_vartheta

/-- The model's assumptions are the variant's. -/
theorem model_estimates_assumptions :
    model_estimates.assumptions = Claims.online_exploration.assumptions_estimates := rfl

/-- **Row E1** ([Gehnen2025Graph] Theorem 5, PDF p.9) read on the model. -/
theorem obligation_Gehnen2025Graph_estimates_0_at_model :
    Claims.online_exploration.obligation_Gehnen2025Graph_estimates_0 model_estimates
        model_estimates_assumptions ↔
      RClaimAt model_estimates.toModel (Bound.finite) (Bound.finite) (Bound.finite)
        (fun _ => True) (fun w => model_estimates.q w) :=
  Iff.rfl

/-- **Row E2** ([Gehnen2025Graph] Theorem 3, PDF p.7, and Remark 4, PDF p.9) read on the model. -/
theorem obligation_lb_Gehnen2025Graph_estimates_0_at_model :
    Claims.online_exploration.obligation_lb_Gehnen2025Graph_estimates_0 model_estimates
        model_estimates_assumptions ↔
      RNeedsAt model_estimates.toModel model_estimates.q
        (fun w => (1 : ℝ) ≤ model_estimates.q w) (fun w => min (model_estimates.q w) 2) :=
  Iff.rfl

/-- **The idle algorithm**: it always chooses the start `s`, which is never a neighbour of the
robot's node (it never leaves `s`), so it never moves. -/
noncomputable def idleAlgorithm : Algorithm where
  next K _ := K.s

/-- The idle algorithm's walk is `[s]` forever. -/
theorem run_idleAlgorithm (I : Instance) : ∀ k, run idleAlgorithm I k = [I.known.s]
  | 0 => rfl
  | k + 1 => by
    have h := run_idleAlgorithm I k
    have hn : ¬ I.known.G.Adj ((run idleAlgorithm I k).getLastD I.known.s)
        (idleAlgorithm.next I.known (view I (run idleAlgorithm I k))) := by
      rw [h]
      exact SimpleGraph.irrefl _
    simp only [run]
    rw [ite_eq_right hn, h]

/-- **The idle algorithm explores no instance**: it never reaches `t ≠ s`. -/
theorem idleAlgorithm_not_solves (I : Instance) : ¬ Solves idleAlgorithm I := by
  rintro ⟨k, hk, -⟩
  rw [run_idleAlgorithm] at hk
  exact I.known.s_ne_t hk

/-- **An admitted world of every `ϑ ≥ 1`**: `K₂` with the interval `[1, θ]`. -/
theorem model_estimates_admitted_world (θ : ℝ) (hθ : 1 ≤ θ) :
    ∃ w : model_estimates.World,
      (∀ alg : model_estimates.Algo, model_estimates.admits alg w) ∧ model_estimates.q w = θ :=
  ⟨pairInstance θ hθ, fun _ => trivial, pairKnown_vartheta θ hθ⟩

/-- **A solver and a failing algorithm**: the precomputing algorithm explores every admitted
instance, the idle algorithm none. -/
theorem model_estimates_solver_vs_failing :
    ∃ solver failing : model_estimates.Algo, ∀ w : model_estimates.World,
      model_estimates.admits solver w ∧ model_estimates.Solves solver w ∧
        model_estimates.admits failing w ∧ ¬ model_estimates.Solves failing w :=
  ⟨precomputed, idleAlgorithm, fun w =>
    ⟨trivial, precomputed_solves w, trivial, idleAlgorithm_not_solves w⟩⟩

/-- **The hypotheses of rows E1 and E2 are satisfiable**: some algorithm explores every admitted
instance (the premise of `RNeedsAt`), and the domains `True` (E1) and `1 ≤ ϑ` (E2) hold at an
admitted instance. -/
theorem model_estimates_rows_nonvacuous :
    (∃ alg : model_estimates.Algo, ∀ w : model_estimates.World,
        model_estimates.admits alg w → model_estimates.Solves alg w) ∧
      ∃ w : model_estimates.World, (∀ alg : model_estimates.Algo, model_estimates.admits alg w) ∧
        (1 : ℝ) ≤ model_estimates.q w := by
  refine ⟨model_estimates_vartheta_solvable, ?_⟩
  obtain ⟨w, hw, hq⟩ := model_estimates_admitted_world 1 le_rfl
  exact ⟨w, hw, hq.ge⟩

end MobilityMatters.Survey.OnlineExploration
