module

public import MobilityMatters.Survey.Decontamination.Goal
public import MobilityMatters.Survey.Decontamination.Models.UnknownMonotone

@[expose] public section

/-!
# The centralised search number of the family `decontamination` (task #56, step 2a)

NEW MODULE (16 Nov 2026), additive: no existing declaration changes.  It gives the instance
benchmark that the survey's competitive-ratio claims of the family compare a team with: the
**monotone connected search number** `mcs(G, v₀)` of [Ilcinkas2009Monotonicity], §1 (HAL
manuscript p. 2): "the search number mcs(G, v0) of a graph G with homebase v0 ∈ V(G) denotes the
smallest number of searchers required to clear the graph in a monotone connected way, starting
from v0, in centralized settings."

**Node version.** Ilcinkas's `mcs` is an **edge**-search number (edges are contaminated and
cleared by traversal).  The family's run model (`Survey/Decontamination/Goal.lean`) counts
contaminated **nodes**; `mcsNumber` is the node version read on that run model.  This is the
family's modelling choice, accepted by the coordinator (APPROVAL #56, Q2, 15 Nov 2026).

**Centralised.** `mcsNumber` quantifies over runs, not over programs: there are no agent
capabilities (memory, identifiers, whiteboards) and the strategy may know the graph.  Moves are
**sequential**, as Ilcinkas §1 defines a strategy ("a sequence of moves of the searchers along the
edges of the graph"): in each round at most one agent changes node, along one edge
(`SequentialMoves`).

| item | Lean | status |
|---|---|---|
| a round moves at most one agent, along one edge | `SequentialMoves` | definition |
| the search number `mcs(G, v₀)`, node version | `mcsNumber` | definition |
| no strategy with no agent clears a nonempty graph | `zero_not_mem_mcsSet` | PROVED |
| `0 < mcsNumber` when some team clears the graph | `mcsNumber_pos` | PROVED |
| a team that clears the graph has at least `mcsNumber` agents | `mcsNumber_le` | PROVED |
| the home-base instances of `model_unknown_monotone` | `homeBase_unknown_monotone` | definition |
| the benchmark at `model_unknown_monotone` | `searchNumber_unknown_monotone` | definition |

`mcsNumber` is an `sInf`: on a graph that no team clears (for instance a disconnected one, where
the agents cannot reach the other components) it is `0`.  Positivity is therefore proved under the
hypothesis that some team clears the graph (`mcsNumber_pos`); the shape `NeedsTeamRatio`
(`Formalization/TeamFromInstance/TeamRatio.lean`) asks `0 < opt w` of each witness instance, so a
junk value `0` never makes a row vacuous.
-/

namespace MobilityMatters.Survey.Decontamination

open Classical

variable {V : Type*} {k : ℕ}

/-- **Sequential moves along edges**: between two consecutive rounds, an agent either stays or
moves to a neighbour of its node, and at most one agent changes node
([Ilcinkas2009Monotonicity], §1: "a search strategy is a sequence of moves of the searchers along
the edges of the graph"). -/
def SequentialMoves (G : SimpleGraph V) (c : Run V k) : Prop :=
  ∀ t, (∀ a, (c (t + 1)).pos a = (c t).pos a ∨ G.Adj ((c t).pos a) ((c (t + 1)).pos a)) ∧
    ∀ a b, (c (t + 1)).pos a ≠ (c t).pos a → (c (t + 1)).pos b ≠ (c t).pos b → a = b

/-- The team sizes with which a **centralised** monotone connected strategy clears `G` from the
home base `v`: there is a run of `k` agents, all starting at `v`, with sequential moves along edges,
that meets the goal of the variant `unknown-monotone` (decontaminated, the clean part connected,
monotone). -/
def mcsSet (G : SimpleGraph V) (v : V) : Set ℕ :=
  {k | ∃ c : Run V k, StartsAt c v ∧ SequentialMoves G c ∧ UnknownMonotoneGoal G c}

/-- **The monotone connected search number** `mcs(G, v)` ([Ilcinkas2009Monotonicity], §1, p. 2),
node version: the fewest agents with which a centralised monotone connected strategy clears `G`
starting from the home base `v`.  (`0` when no team clears `G`; see the module docstring.) -/
noncomputable def mcsNumber (G : SimpleGraph V) (v : V) : ℕ :=
  sInf (mcsSet G v)

/-- With no agent nothing is guarded, so the contamination never shrinks. -/
theorem univ_subset_contaminated_of_zero {G : SimpleGraph V} {c : Run V 0}
    (h0 : InitiallyContaminated c) (hr : Recontamination G c) (t : ℕ) :
    Set.univ ⊆ (c t).contaminated := by
  induction t with
  | zero =>
    intro x _
    rw [h0]
    rintro ⟨a, _⟩
    exact a.elim0
  | succ t ih =>
    intro x _
    rw [hr t]
    refine ⟨?_, x, ih (Set.mem_univ x), ?_, Relation.ReflTransGen.refl⟩
    · rintro ⟨a, _⟩; exact a.elim0
    · rintro ⟨a, _⟩; exact a.elim0

/-- **No agent, no decontamination**: on a nonempty graph, no run of `0` agents meets the goal of
the family, so `0` is not a team that clears the graph. -/
theorem zero_not_mem_mcsSet [Nonempty V] (G : SimpleGraph V) (v : V) : 0 ∉ mcsSet G v := by
  rintro ⟨c, _, _, hgoal, _, _⟩
  obtain ⟨h0, hr, T, hT⟩ := (goal_iff G c).1 hgoal
  have := univ_subset_contaminated_of_zero h0 hr T
  rw [hT] at this
  exact this (Set.mem_univ (Classical.arbitrary V))

/-- **The search number is positive** on a nonempty graph that some team clears. -/
theorem mcsNumber_pos [Nonempty V] {G : SimpleGraph V} {v : V} (h : (mcsSet G v).Nonempty) :
    0 < mcsNumber G v := by
  rcases Nat.eq_zero_or_pos (mcsNumber G v) with h0 | h0
  · exact absurd (h0 ▸ Nat.sInf_mem h) (zero_not_mem_mcsSet G v)
  · exact h0

/-- A team that clears the graph has at least `mcsNumber` agents. -/
theorem mcsNumber_le {G : SimpleGraph V} {v : V} {k : ℕ} (h : k ∈ mcsSet G v) :
    mcsNumber G v ≤ k :=
  Nat.sInf_le h

end MobilityMatters.Survey.Decontamination

namespace MobilityMatters.Survey.Decontamination.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- **The home-base instances** of the model of the variant `unknown-monotone`: all the agents start
on one node, the home base (`StartsAt`, read on the instance's start).  The family's setting
("Agents move along edges from a home base `s`, the node where they all start"); without it the
competitive-ratio row is trivial (APPROVAL #56 (2/2), (b)). -/
def homeBase_unknown_monotone (w : model_unknown_monotone.World) : Prop :=
  ∃ v : Fin w.n, ∀ a, w.start a = v

/-- **The benchmark at the model of the variant `unknown-monotone`**: the search number of the
instance's graph from its home base, the node of the first agent (the instance has at least one
agent, `hteam`).  On a home-base instance (`homeBase_unknown_monotone`) every agent starts there. -/
noncomputable def searchNumber_unknown_monotone (w : model_unknown_monotone.World) : ℕ :=
  mcsNumber w.H (w.start ⟨0, w.hteam⟩)

/-- On a home-base instance the benchmark is the search number from the home base. -/
theorem searchNumber_unknown_monotone_of_homeBase {w : model_unknown_monotone.World} {v : Fin w.n}
    (h : ∀ a, w.start a = v) : searchNumber_unknown_monotone w = mcsNumber w.H v := by
  simp only [searchNumber_unknown_monotone, h]

end MobilityMatters.Survey.Decontamination.Models
