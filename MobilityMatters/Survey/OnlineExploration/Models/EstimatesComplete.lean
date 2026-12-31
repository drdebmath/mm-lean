module

public import MobilityMatters.Survey.OnlineExploration.EstimateModels
public import MobilityMatters.Survey.OnlineExploration.Models.Estimates

@[expose] public section

/-!
# The model of the variant `estimates-complete` of the family `online-exploration`

GENERATED FILE, by `scripts/generate_models.py` (`online_exploration_variant_models`, hub task 831).

The family `online-exploration` has no assembler; this variant is **routed** to the native model
`model_estimates_complete_vartheta` of `Survey/OnlineExploration/EstimateModels.lean` (task #60),
built on the engine `Assemble/WeightEstimates.lean` ([Gehnen2025Graph], Definition 2, PDF p.3).

Reading of the survey's record (`problems/exploration/online-exploration.json#/variants/6`;
direction = undirected, dynamics = static, knowledge = estimates, node-ids = labelled,
topology = complete):

* **World / admissible starts**: a GEEWE instance on the complete graph `K_n` of the labelled
  nodes `Fin n` with **one uniform announced interval** `[ℓ, ϑℓ]` on every edge (Theorem 6,
  Corollary 8 and Theorem 10 read "uniform announced edge weights `[1, α]`"; the scale `ℓ` does
  not change a ratio), a start `s` and an end `t ≠ s` (Corollary 8, p.11: "distinct start- and end
  vertices"; p.3), and true weights inside the interval.  Every such instance is admitted
  (`admits` is `True`).
* **Observations**: the known data, the walk so far and the weights of the edges with a visited
  endpoint (revealed on arrival, Definition 2); an unrevealed weight is not in the view.
* **Scheduler**: one robot, one move per step along an edge (sequential, deterministic).
* **Goal**: the walk has visited every node and stands at `t` (`Solves`).
* **Resource measures**: `cost` = the competitive ratio on the instance, travelled weight / offline
  optimum; `q` = `ϑ` (the paper's `α`); `time` = `⌈ratio⌉₊`; `bits = colours = 0` (unbounded
  memory, p.2; no memory row); `team = agents = 1`.
* **Unbounded computation** (the row's `assumes`): an algorithm is any function of the view, so
  the adaptive exploration algorithm (recompute, after every step, a walk through the unvisited
  nodes that is shortest when unrevealed weights take their upper ends) is an algorithm of the
  model.
* **Exclusions**: `s = t` is excluded by the source (Corollary 8, p.11).  Remark 11 (`ϑ > 2`,
  bound `3/2`, p.12) is on complete graphs (the same `K_{2j}` construction) but outside the
  rows' domain `ϑ ≤ 2`; Corollary 9 (`K_{j,j}`, `K_{j+1,j}`, p.11) and the bipartite lower bound
  (p.12) are outside `topology = complete`.  None is a row: NOT STATED.  Randomised algorithms
  are not in the model (the source's algorithms are deterministic).

| source | Lean | status |
|---|---|---|
| model, assumptions | `model_estimates_complete`, `model_estimates_complete_assumptions` | DEFINED, PROVED (`rfl`) |
| [Gehnen2025Graph] Thm 6 p.10, Cor 8 p.11 (ratio `(1+ϑ)/2` for `ϑ < 2`, row EC1) | `obligation_Gehnen2025Graph_estimates_complete_0_at_model` | bound to the model (`Iff.rfl`); row STATED ONLY (withheld: the engine has no adaptive exploration algorithm and the analysis of Thm 6 is not formalised) |
| [Gehnen2025Graph] Thm 10 p.12 (`(1+ϑ)/2` for `1 ≤ ϑ ≤ 2`, row EC2) | `obligation_lb_Gehnen2025Graph_estimates_complete_0_at_model` | bound to the model (`Iff.rfl`); row STATED ONLY (withheld: the adversary on `K_{2k}` is not formalised) |
| [Gehnen2025Graph] Cor 8 and Thm 10 (tight for `ϑ < 2`, row EC3) | `obligation_optimal_time_estimates_complete_at_model` | bound to the model (`Iff.rfl`); row STATED ONLY (withheld) |
| Remark 11, Corollary 9, bipartite lower bound | none | NOT STATED (outside the variant) |
| an admitted world of every `ϑ ≥ 1` | `model_estimates_complete_admitted_world` | PROVED |
| a solver and a failing algorithm | `model_estimates_complete_solver_vs_failing` | PROVED |
| the hypotheses of EC1, EC2 and EC3 are satisfiable | `model_estimates_complete_rows_nonvacuous` | PROVED |
-/

namespace MobilityMatters.Survey.OnlineExploration

open MobilityMatters.Formalization
open MobilityMatters.Assemble.WeightEstimates

/-- **The model of `online-exploration/estimates-complete`**: routed to
`model_estimates_complete_vartheta` (task #60). -/
noncomputable abbrev model_estimates_complete : Model.WithReal "estimateRatio" :=
  model_estimates_complete_vartheta

/-- The model's assumptions are the variant's. -/
theorem model_estimates_complete_assumptions :
    model_estimates_complete.assumptions =
      Claims.online_exploration.assumptions_estimates_complete := rfl

/-- **Row EC1** ([Gehnen2025Graph] Theorem 6, PDF p.10, and Corollary 8, PDF p.11) read on the
model. -/
theorem obligation_Gehnen2025Graph_estimates_complete_0_at_model :
    Claims.online_exploration.obligation_Gehnen2025Graph_estimates_complete_0
        model_estimates_complete model_estimates_complete_assumptions ↔
      RClaimAt model_estimates_complete.toModel (Bound.finite) (Bound.finite) (Bound.finite)
        (fun w => model_estimates_complete.q w < 2)
        (fun w => ((1 : ℝ) + model_estimates_complete.q w) / 2) :=
  Iff.rfl

/-- **Row EC2** ([Gehnen2025Graph] Theorem 10, PDF p.12) read on the model. -/
theorem obligation_lb_Gehnen2025Graph_estimates_complete_0_at_model :
    Claims.online_exploration.obligation_lb_Gehnen2025Graph_estimates_complete_0
        model_estimates_complete model_estimates_complete_assumptions ↔
      RNeedsAt model_estimates_complete.toModel model_estimates_complete.q
        (fun w => (1 : ℝ) ≤ model_estimates_complete.q w ∧ model_estimates_complete.q w ≤ 2)
        (fun w => ((1 : ℝ) + model_estimates_complete.q w) / 2) :=
  Iff.rfl

/-- **Row EC3** ([Gehnen2025Graph] Corollary 8 and Theorem 10, PDF pp.11–12) read on the model. -/
theorem obligation_optimal_time_estimates_complete_at_model :
    Claims.online_exploration.obligation_optimal_time_estimates_complete
        model_estimates_complete model_estimates_complete_assumptions ↔
      RClaimAt model_estimates_complete.toModel (Bound.finite) (Bound.finite) (Bound.finite)
          (fun w => model_estimates_complete.q w < 2)
          (fun w => ((1 : ℝ) + model_estimates_complete.q w) / 2) ∧
        RNeedsAt model_estimates_complete.toModel model_estimates_complete.q
          (fun w => (1 : ℝ) ≤ model_estimates_complete.q w ∧ model_estimates_complete.q w < 2)
          (fun w => ((1 : ℝ) + model_estimates_complete.q w) / 2) :=
  Iff.rfl

/-- **An admitted world of every `ϑ ≥ 1`**: `K₂` with the uniform interval `[1, θ]`. -/
theorem model_estimates_complete_admitted_world (θ : ℝ) (hθ : 1 ≤ θ) :
    ∃ w : model_estimates_complete.World,
      (∀ alg : model_estimates_complete.Algo, model_estimates_complete.admits alg w) ∧
        model_estimates_complete.q w = θ :=
  ⟨⟨pairInstance θ hθ, pairKnown_uniformComplete θ hθ⟩, fun _ => trivial,
    pairKnown_vartheta θ hθ⟩

/-- **A solver and a failing algorithm**: the precomputing algorithm explores every admitted
instance, the idle algorithm (task #830) none, since `t ≠ s`. -/
theorem model_estimates_complete_solver_vs_failing :
    ∃ solver failing : model_estimates_complete.Algo, ∀ w : model_estimates_complete.World,
      model_estimates_complete.admits solver w ∧ model_estimates_complete.Solves solver w ∧
        model_estimates_complete.admits failing w ∧ ¬ model_estimates_complete.Solves failing w :=
  ⟨precomputed, idleAlgorithm, fun w =>
    ⟨trivial, precomputed_solves w.1, trivial, idleAlgorithm_not_solves w.1⟩⟩

/-- **The hypotheses of rows EC1, EC2 and EC3 are satisfiable**: some algorithm explores every
admitted instance (the premise of `RNeedsAt`), and the domains `ϑ < 2` (EC1, EC3),
`1 ≤ ϑ ≤ 2` (EC2) and `1 ≤ ϑ < 2` (EC3) hold at an admitted instance. -/
theorem model_estimates_complete_rows_nonvacuous :
    (∃ alg : model_estimates_complete.Algo, ∀ w : model_estimates_complete.World,
        model_estimates_complete.admits alg w → model_estimates_complete.Solves alg w) ∧
      ∃ w : model_estimates_complete.World,
        (∀ alg : model_estimates_complete.Algo, model_estimates_complete.admits alg w) ∧
          (1 : ℝ) ≤ model_estimates_complete.q w ∧ model_estimates_complete.q w < 2 ∧
            model_estimates_complete.q w ≤ 2 := by
  refine ⟨model_estimates_complete_vartheta_solvable, ?_⟩
  obtain ⟨w, hw, hq⟩ := model_estimates_complete_admitted_world 1 le_rfl
  refine ⟨w, hw, ?_, ?_, ?_⟩ <;> rw [hq] <;> norm_num

end MobilityMatters.Survey.OnlineExploration
