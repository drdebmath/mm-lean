module

public import MobilityMatters.Survey.DecidingAgents.Models.Base
public import MobilityMatters.Survey.DecidingAgents.Models.Assumptions.Base
public import MobilityMatters.Formalization.Claims.DecidingAgents.Base
public import MobilityMatters.Survey.DecidingAgents.Proofs
public import MobilityMatters.Survey.DecidingAgents.LoneAgent

@[expose] public section

/-!
# Deciding agents, variant `base`: the time-optimality row (hub task 412)

Fraigniaud & Pelc, "Decidability classes for mobile agents computing", arXiv 1011.2719
(`papers/Fraigniaud2017Decidability`). The row was restated by the audit, hub task 191
(APPROVAL #191 of 18 Nov 2026, Q3): no algorithm decides `path`, none decides `tree`, none decides
`#nodes`, on the simple graphs of `model_base` (any number `k ≥ 1` of agents, not known to them,
told nothing about the graph).

| source | Lean | status |
|---|---|---|
| p.4 "whether `G` is a path, a tree, or has a given number of nodes cannot be decided" (optimality of time: impossible) | `obligation_optimal_time_base` | PROVED |

## The arguments

The variant admits a lone agent (`k = 1`, `Team.ok .unknown 1`), and the agents are told neither
`n` nor `k` (`axes_base.knowledge = .none`, team unknown), so one algorithm for every team must in
particular work for one agent; the contract of #191 (B-lb, B-time) reads the base rows this way
("inherited from the single-agent setting"). On the lone-agent instances:

* **`path` and `tree`** (p.4 and footnote 2): a lone agent that decides after `T` rounds cannot
  tell the consistently labelled 3-cycle `cycleG` (port 0 forward, port 1 backward) from the centre
  of the consistently labelled path on `2T + 3` nodes (`Proofs.simulation`). The path is a path
  (`pathGraphIso`) and a tree (`pathG_isTree`: Mathlib's `pathGraph` is connected and acyclic,
  every edge being a bridge, `pathGraph_isAcyclic`); the 3-cycle is neither
  (`cycleG_not_pathGraph`, `cycleG_not_tree`: an explicit cycle walk). One lemma
  (`lone_fails_path_cycle`) serves both problems.
* **`#nodes`** (p.3, p.4; for a lone agent the covering argument recorded by the coordinator's
  ruling on #191, follow-up: consistently labelled cycles `C_m` and `C_2m` are indistinguishable to
  one agent given `m`): the agent has the input `natBits 3` on the 3-cycle (a yes-instance) and on
  the consistently labelled 6-cycle `ring6G` (a no-instance). Its view is `(2, entry, ∅)` in every
  round on both, and the entry port depends on the port taken only, so its state, entry port and
  decision are the same in every round (`ring_simulation`); it errs on one of them.

## Declared deviations of the audit the proof relies on (#191)

* D1: the class of each conjunct carries `w.c.g.Simple` (the engine's `InstanceOk` admits loops
  and parallel edges); all four witness graphs are simple (`cycleG_simple`, `pathG_simple`,
  `ring6G_simple`).
* D2: the problem is fixed in the class (`w.prob = pathProb`, `treeProb`, `nodesProb`).
* D3: problems read no identifiers; programs are arbitrary functions with unbounded state (a
  superset of the paper's Turing machines), so the impossibility is at least the paper's.
* `nodesProb` puts the integer in the input (`natBits m` at every agent, `c.g.n = m`), as
  recorded in the tracker fidelity notes of #191.

## Shared lemmas

Every lemma named above lives in `Survey/DecidingAgents/LoneAgent.lean` (hub task 455), stated
for any decide-axes value with `knowledge = .none` and a team that admits a lone agent; this file
instantiates it at `axes_base` (`knowledge = .none`, `team = .unknown`, both by `rfl`).
`Survey/DecidingAgents/Proofs.lean` is imported for its lemmas (`cycleG`, `pathG`, `simulation`);
since #191 it proves no generated row.
-/

namespace MobilityMatters.Survey.DecidingAgents.RowsBase

open MobilityMatters.Formalization
open MobilityMatters.Assemble.DecidingAgents
open MobilityMatters.Survey.DecidingAgents.Models
open MobilityMatters.Survey.DecidingAgents.Problems
open MobilityMatters.Survey.DecidingAgents.Proofs

/-- **[Fraigniaud2017Decidability], p.4**: no team of agents (in particular no lone agent) decides
any of `path`, `tree` and `#nodes` on the simple graphs (`model_base`), so the time is
impossible. -/
theorem obligation_optimal_time_base :
    Claims.deciding_agents.obligation_optimal_time_base model_base model_base_assumptions := by
  unfold Claims.deciding_agents.obligation_optimal_time_base
  exact ⟨LoneAgent.questionOnT_of_fails axes_base pathProb
      (LoneAgent.lone_path_fails axes_base rfl (Or.inl rfl)),
    LoneAgent.questionOnT_of_fails axes_base treeProb
      (LoneAgent.lone_tree_fails axes_base rfl (Or.inl rfl)),
    LoneAgent.questionOnT_of_fails axes_base nodesProb
      (LoneAgent.lone_nodes_fails axes_base rfl (Or.inl rfl))⟩

end MobilityMatters.Survey.DecidingAgents.RowsBase
