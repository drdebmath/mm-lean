module

public import MobilityMatters.Assemble.GraphAgents.Core
public import MobilityMatters.Survey.MdsAgents.Goal
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Goal

@[expose] public section

/-!
# The goal of the family (13 Nov 2026; in a round, with dispersion, hub task 127, 17 Nov 2026)

The reading of the goal of the family on an execution.  Part of the split of the graph-agent
engine by assumption (`ownscratch/assumption-split-agents/`).

**17 Nov 2026 (hub task 127, APPROVAL #127, F2 (a) and F7).**

* **F7, the round.**  `holdsAt` read the run, not the round, so the engine's time (`leastTime`,
  the first round in which `holdsAt` holds) was `0` for every algorithm that solves.  The goal
  is now read **in a round**: `mdsAgentsHoldsAt e t` holds when the goal holds at round `t`
  and in every later round, with one fixed set `S` (the convention of APPROVAL #125).
* **F2 (a), the dispersion.**  [Chand2023Cover] Definition 1 (PDF p. 5): \"i) there is a robot
  at each node of G ii) … a self-identified subset of robots, coloured black … forms a minimal
  dominating set\"; [Chand2026MDS] §1.3.1: the algorithm \"repositions these n agents across
  the nodes of G\".  The old reading omitted (i); `mdsAgentsHoldsAt` asks for an agent on every
  node (`Function.Surjective` of the positions).
* The set is **minimal** dominating (not minimum): [Chand2023Cover] Definition 1;
  [Chand2026MDS] Definition 2.2 \"no proper subset … is dominating\".

| source | Lean name | status |
|---|---|---|
| [Chand2023Cover] Def. 1 (i) + (ii), in a round (APPROVAL #127) | `mdsAgentsHoldsAt` | DEFINED |
| the goal on a run: in some round | `mdsAgentsRead` | DEFINED |
| the goal, once it holds, holds in every later round | `mdsAgentsHoldsAt_mono` | PROVED |
| the run reading is the goal in some round | `mdsAgentsRead_iff` | PROVED |
| in such a round, the marked set (the nodes of the black agents) is the set `S` | `markedSetOf_eq_of_mdsAgentsHoldsAt` | PROVED |
| sanity, non-trivial: if no agent ever declares itself black, the goal fails in every round | `not_mdsAgentsHoldsAt_of_no_flag` | PROVED |
-/

namespace MobilityMatters.Assemble.GraphAgents

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Goals
open MobilityMatters.Problems
open MobilityMatters.Schedule
open MobilityMatters.Specs
open AtlasAxis

/-- The **goal** of the family `mds-agents`, read **in the round `t`** of an execution: there
is a minimal dominating set `S` of the graph such that, in round `t` and in every later round,
an agent stands on every node, and the flag of every agent says whether its node is in `S`
([Chand2023Cover], Definition 1 (i) and (ii); APPROVAL #127, F2 (a) and F7). -/
noncomputable def mdsAgentsHoldsAt {a : GraphAgentAlgorithm} {w : GraphAgentInstance}
    (e : GraphAgentExecution a w) (t : ℕ) : Prop :=
  ∃ S : Set (Fin w.n), Specs.IsMinimalDominating w.H S ∧
    ∀ t' ≥ t, Function.Surjective (agentPosition e t') ∧
      ∀ i, (flagOf (algorithmOutput e t' i) = true ↔ agentPosition e t' i ∈ S)

/-- The **goal** of the family `mds-agents`, read on an execution: it holds in some round
([Chand2023Cover], Definition 1). -/
noncomputable def mdsAgentsRead {a : GraphAgentAlgorithm} {w : GraphAgentInstance}
    (e : GraphAgentExecution a w) : Prop :=
  ∃ t, mdsAgentsHoldsAt e t

/-- **The goal in a round holds in every later round** (the convention of APPROVAL #125). -/
theorem mdsAgentsHoldsAt_mono {a : GraphAgentAlgorithm} {w : GraphAgentInstance}
    {e : GraphAgentExecution a w} {t t' : ℕ} (h : mdsAgentsHoldsAt e t) (htt' : t ≤ t') :
    mdsAgentsHoldsAt e t' := by
  obtain ⟨S, hS, h⟩ := h
  exact ⟨S, hS, fun s hs => h s (le_trans htt' hs)⟩

/-- **The run reading is the goal in some round.** -/
theorem mdsAgentsRead_iff {a : GraphAgentAlgorithm} {w : GraphAgentInstance}
    (e : GraphAgentExecution a w) : mdsAgentsRead e ↔ ∃ t, mdsAgentsHoldsAt e t :=
  Iff.rfl

/-- **In a round of the goal, the marked set is the set `S`**: the nodes of the agents that
declare themselves black ([Chand2023Cover], Definition 1) are exactly the nodes of `S`, since
every node carries an agent and the flags are right. -/
theorem markedSetOf_eq_of_mdsAgentsHoldsAt {a : GraphAgentAlgorithm} {w : GraphAgentInstance}
    {e : GraphAgentExecution a w} {t : ℕ} {S : Set (Fin w.n)}
    (h : ∀ t' ≥ t, Function.Surjective (agentPosition e t') ∧
      ∀ i, (flagOf (algorithmOutput e t' i) = true ↔ agentPosition e t' i ∈ S))
    {t' : ℕ} (ht' : t ≤ t') :
    markedSetOf (fun t i => flagOf (algorithmOutput e t i)) (agentPosition e) t' = S := by
  obtain ⟨hsurj, hflag⟩ := h t' ht'
  ext v
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact (hflag i).mp hi
  · intro hv
    obtain ⟨i, rfl⟩ := hsurj v
    exact ⟨i, (hflag i).mpr hv, rfl⟩

/-- **Sanity, the goal is not trivial**: if no agent ever declares itself black, the goal fails
in every round of every execution with at least one agent -- a dominating set of a nonempty
graph is nonempty, one of its nodes carries an agent, and that agent must be black. -/
theorem not_mdsAgentsHoldsAt_of_no_flag {a : GraphAgentAlgorithm} {w : GraphAgentInstance}
    (e : GraphAgentExecution a w) (t : ℕ) (i₀ : Fin a.program.agents)
    (hflag : ∀ t i, flagOf (algorithmOutput e t i) = false) : ¬ mdsAgentsHoldsAt e t := by
  rintro ⟨S, hMD, h⟩
  obtain ⟨hsurj, hknow⟩ := h t le_rfl
  obtain ⟨s, hs⟩ : S.Nonempty := by
    rcases hMD.1 (agentPosition e t i₀) with hv | ⟨u, hu, -⟩
    · exact ⟨_, hv⟩
    · exact ⟨u, hu⟩
  obtain ⟨j, hj⟩ := hsurj s
  have htrue := (hknow j).mpr (by rw [hj]; exact hs)
  rw [hflag t j] at htrue
  exact Bool.false_ne_true htrue

end MobilityMatters.Assemble.GraphAgents

-- ## The meaning of the goal (13 Nov 2026; in a round, hub task 127, 17 Nov 2026)

namespace MobilityMatters.Assemble.GraphAgents.Assumptions.Family.MdsAgents.Goal

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Problems
open MobilityMatters.Schedule
open MobilityMatters.Specs
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Assumptions

/-- **The goal of the family `mdsAgents`**: in a round, the goal holds from that round on
(`mdsAgentsHoldsAt`); on a run, it holds in some round (`mdsAgentsRead`). -/
noncomputable def meaning : Family.Goal.Meaning where
  live := false
  isBlackHole := (MobilityMatters.Assemble.GraphAgents.GraphAgentFamily.mdsAgents = .blackHoleSearch)
  isExploration := (MobilityMatters.Assemble.GraphAgents.GraphAgentFamily.mdsAgents = .exploration)
  isRendezvous := (MobilityMatters.Assemble.GraphAgents.GraphAgentFamily.mdsAgents = .rendezvous)
  holdsAt := fun _ _ _ {_} {_} e t =>
      mdsAgentsHoldsAt e t
  read := fun _ _ _ _ _ e =>
      mdsAgentsRead e

end MobilityMatters.Assemble.GraphAgents.Assumptions.Family.MdsAgents.Goal
