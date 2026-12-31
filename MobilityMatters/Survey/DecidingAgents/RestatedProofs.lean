module

public import MobilityMatters.Survey.DecidingAgents.Problems
public import MobilityMatters.Survey.DecidingAgents.Proofs
public import MobilityMatters.Survey.DecidingAgents.LoneAgent
public import MobilityMatters.Formalization.Claims.DecidingAgents.Base
public import MobilityMatters.Formalization.Claims.DecidingAgents.Single

@[expose] public section

/-!
# Deciding agents: the restated `path` impossibility rows (hub task 342)

Fraigniaud & Pelc [Fraigniaud2017Decidability], p.4 and footnote 2: no algorithm decides whether
the graph is a path. Task 191 restated the rows as `QuestionOnT` over the concrete model, on
`pathProb` and simple graphs. A lone agent deciding after `T` rounds cannot tell the centre of
the consistently labelled path on `2T + 3` nodes (`pathG`, simple, `≃g pathGraph (2T+3)`) from
the consistently labelled 3-cycle (`cycleG`, simple, isomorphic to no path), so it errs on one
of them (`lone_agent_path_fails`); `base` admits a lone agent (team unknown), `single` has one.

| source | Lean | status |
|---|---|---|
| p.4 + fn. 2, `path` not decidable (`base`) | `obligation_lb_Fraigniaud2017Decidability_base_0`, `obligation_optimal_memory_base` | PROVED |
| p.4 + fn. 2, `path` not decidable (`single`) | `obligation_lb_Fraigniaud2017Decidability_single_0`, `obligation_optimal_memory_single` | PROVED |

The lone-agent witnesses (`cycleG_simple`, `pathG_simple`, `cycleG_adj_of_ne`,
`cycleG_not_pathGraph_three`, `cycleG_not_pathGraph`, `pathGraph_adj_iff`, `pathGraphIso`) live in
`Survey/DecidingAgents/LoneAgent.lean` (hub task 455) and are re-exported here under their old
names; `lone_agent_path_fails` and `questionOnT_path_of_lone` keep their statements and are now
`LoneAgent.lone_path_fails` and `LoneAgent.questionOnT_of_fails`.
-/
namespace MobilityMatters.Survey.DecidingAgents.RestatedProofs

open MobilityMatters.Formalization
open MobilityMatters.Assemble.DecidingAgents
open MobilityMatters.Survey.DecidingAgents.Models
open MobilityMatters.Survey.DecidingAgents.Problems
open MobilityMatters.Survey.DecidingAgents.Proofs

/- The old names of the witnesses moved to `LoneAgent.lean` (hub task 455). -/
export MobilityMatters.Survey.DecidingAgents.LoneAgent (cycleG_simple pathG_simple
  cycleG_adj_of_ne cycleG_not_pathGraph_three cycleG_not_pathGraph pathGraph_adj_iff pathGraphIso)

/-- **A lone agent told nothing cannot decide `path` on simple graphs**
([Fraigniaud2017Decidability], p.4 and footnote 2). In a variant whose agents are told nothing
(`knowledge = .none`) and whose team is `unknown` or `single`, no algorithm decides every admitted
instance whose problem is `pathProb` and whose graph is simple: the lone agent errs on the
consistently labelled 3-cycle or at the centre of the path on `2T + 3` nodes. The old name of
`LoneAgent.lone_path_fails`, with the same statement. -/
theorem lone_agent_path_fails (ax : DecideAxes) (hknow : ax.knowledge = .none)
    (hteam : ax.team = .unknown ∨ ax.team = .single) (alg : Problem → Program) :
    ¬ ∀ w, InstanceOk ax w → (w.prob = pathProb ∧ w.c.g.Simple) → DSolves ax alg w :=
  LoneAgent.lone_path_fails ax hknow hteam alg

/-- The restated `path` row shape: under the hypotheses of `lone_agent_path_fails`, the
assembled model satisfies `QuestionOnT` (all four bounds `.finite`) on the class
`w.prob = pathProb ∧ w.c.g.Simple`. Obtained from `LoneAgent.lone_path_fails` by
`LoneAgent.questionOnT_of_fails`; the four rows below are instances of it. -/
theorem questionOnT_path_of_lone (ax : DecideAxes) (hknow : ax.knowledge = .none)
    (hteam : ax.team = .unknown ∨ ax.team = .single) :
    QuestionOnT (assemble ax decidingGoal)
      (fun w : DInstance => w.prob = pathProb ∧ w.c.g.Simple)
      .finite .finite .finite .finite :=
  LoneAgent.questionOnT_of_fails ax pathProb (LoneAgent.lone_path_fails ax hknow hteam)

/-- **Row `obligation_lb_Fraigniaud2017Decidability_base_0`** ([Fraigniaud2017Decidability],
p.4 and footnote 2): `path` is not decidable in `model_base` (any number of agents, told
nothing), on simple graphs; `questionOnT_path_of_lone` with `axes_base` (team `unknown`). -/
theorem obligation_lb_Fraigniaud2017Decidability_base_0 :
    Claims.deciding_agents.obligation_lb_Fraigniaud2017Decidability_base_0 model_base rfl := by
  unfold Claims.deciding_agents.obligation_lb_Fraigniaud2017Decidability_base_0
  exact questionOnT_path_of_lone axes_base rfl (Or.inl rfl)

/-- **Row `obligation_optimal_memory_base`**: the same statement as the lower-bound row of
`base` (`path` is not decidable in `model_base` on simple graphs), proved the same way. -/
theorem obligation_optimal_memory_base :
    Claims.deciding_agents.obligation_optimal_memory_base model_base rfl := by
  unfold Claims.deciding_agents.obligation_optimal_memory_base
  exact questionOnT_path_of_lone axes_base rfl (Or.inl rfl)

/-- **Row `obligation_lb_Fraigniaud2017Decidability_single_0`** ([Fraigniaud2017Decidability],
p.4 and footnote 2): `path` is not decidable in `model_single` (one agent, told nothing), on
simple graphs; `questionOnT_path_of_lone` with `axes_single` (team `single`). -/
theorem obligation_lb_Fraigniaud2017Decidability_single_0 :
    Claims.deciding_agents.obligation_lb_Fraigniaud2017Decidability_single_0 model_single rfl := by
  unfold Claims.deciding_agents.obligation_lb_Fraigniaud2017Decidability_single_0
  exact questionOnT_path_of_lone axes_single rfl (Or.inr rfl)

/-- **Row `obligation_optimal_memory_single`**: the same statement as the lower-bound row of
`single` (`path` is not decidable in `model_single` on simple graphs), proved the same way. -/
theorem obligation_optimal_memory_single :
    Claims.deciding_agents.obligation_optimal_memory_single model_single rfl := by
  unfold Claims.deciding_agents.obligation_optimal_memory_single
  exact questionOnT_path_of_lone axes_single rfl (Or.inr rfl)

end MobilityMatters.Survey.DecidingAgents.RestatedProofs
