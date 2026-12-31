module

public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Faults

@[expose] public section

/-!
# Faults `strong-byzantine`

Strong Byzantine faults: arbitrary behaviour, labels may be forged.

**Faulty agents walk** (hub task 355, FU-2, engine finding GA-byz-move): in every round an agent
of the faulty set `F` stays on its node or moves to a neighbour (`w.H.Adj`, the relation the good
agents move along), as in the sources ([Dieudonne2014Mischief] p.1:3; [Banerjee2025OrientedGridsFT]
p.4).  Before 4 Dec 2026 the faulty agents were unconstrained in position.  The positions are read
off the run `e` in both `execOk` and `execOkG` (the view changes only the step).  The exploration
models that use this meaning with budget `0` (`Survey/Exploration/Models/{Stop, KnownN, Perpetual,
TreesStop, TreesReturn, TreesPerpetual, DesignerPorts, DirectedLabelled, DynamicLabelled}`) have
`F = ∅`, so the conjunct is vacuous there; their runs are built through `execOk_of_follows`.

The survey's assumption: `site/assumptions/a/mobile-agents-on-graphs--faults--strong-byzantine.html`.  Part of the split of
the graph-agent engine by assumption (13 Nov 2026, `ownscratch/assumption-split-agents/`); the old engine's
reading of the value (`Assemble/GraphAgents.lean`) is this meaning (`Assemble/GraphAgents/SplitCheck.lean`).
-/

namespace MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Faults.StrongByzantine

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Problems
open MobilityMatters.Schedule
open MobilityMatters.Specs
open MobilityMatters.Assemble.GraphAgents

/-- **Faults `strong-byzantine`**. -/
def meaning : Meaning where
  isNone := (MobilityMatters.Common.Faults.strongByzantine = .none)
  execOk := fun c _ {w} {p} _ e => ∃ F : Set (Fin p.agents),
        MobilityMatters.Common.AtMostFaulty c F ∧
          (∀ t i, i ∉ F → e.FollowsStep t i) ∧
          (∀ i ∈ F, i ∉ goodTeamOf (p := p) (w := w)) ∧
          (∀ t, ∀ i ∈ F, agentPosition e (t + 1) i = agentPosition e t i ∨
            w.H.Adj (agentPosition e t i) (agentPosition e (t + 1) i))
  execOkG := fun b c _ {w} {p} _ e => ∃ F : Set (Fin p.agents),
        MobilityMatters.Common.AtMostFaulty c F ∧
          (∀ t i, i ∉ F → (e.viewAs b).FollowsStep t i) ∧
          (∀ i ∈ F, i ∉ goodTeamOf (p := p) (w := w)) ∧
          (∀ t, ∀ i ∈ F, agentPosition e (t + 1) i = agentPosition e t i ∨
            w.H.Adj (agentPosition e t i) (agentPosition e (t + 1) i))

/-- The plain reading of the guard. -/
theorem isNone_iff : meaning.isNone ↔ False := by
  simp [meaning]

/-- **The faulty agents walk**: the walking conjunct of `execOk`. -/
theorem execOk_walks {c : ℕ} {vis : (w : GraphAgentInstance) → Fin w.team → Option ℕ}
    {w : GraphAgentInstance} {p : GraphAgentProgram} {h : p.agents = w.team}
    {e : Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w)}
    (he : meaning.execOk c vis h e) :
    ∃ F : Set (Fin p.agents), MobilityMatters.Common.AtMostFaulty c F ∧
      (∀ t i, i ∉ F → e.FollowsStep t i) ∧
      (∀ t, ∀ i ∈ F, agentPosition e (t + 1) i = agentPosition e t i ∨
        w.H.Adj (agentPosition e t i) (agentPosition e (t + 1) i)) := by
  obtain ⟨F, hF, hfol, -, hwalk⟩ := he
  exact ⟨F, hF, hfol, hwalk⟩

/-- **The faulty agents walk**: the walking conjunct of `execOkG`. -/
theorem execOkG_walks {b : Bool} {c : ℕ} {vis : (w : GraphAgentInstance) → Fin w.team → Option ℕ}
    {w : GraphAgentInstance} {p : GraphAgentProgram} {h : p.agents = w.team}
    {e : Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w)}
    (he : meaning.execOkG b c vis h e) :
    ∃ F : Set (Fin p.agents), MobilityMatters.Common.AtMostFaulty c F ∧
      (∀ t i, i ∉ F → (e.viewAs b).FollowsStep t i) ∧
      (∀ t, ∀ i ∈ F, agentPosition e (t + 1) i = agentPosition e t i ∨
        w.H.Adj (agentPosition e t i) (agentPosition e (t + 1) i)) := by
  obtain ⟨F, hF, hfol, -, hwalk⟩ := he
  exact ⟨F, hF, hfol, hwalk⟩

/-- **Without faulty agents the walking conjunct is vacuous**: a run in which every agent follows
the step meets the meaning, with `F = ∅` (the exploration models with budget `0`). -/
theorem execOk_of_follows (c : ℕ) (vis : (w : GraphAgentInstance) → Fin w.team → Option ℕ)
    {w : GraphAgentInstance} {p : GraphAgentProgram} (h : p.agents = w.team)
    (e : Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w))
    (hfol : ∀ t i, e.FollowsStep t i) :
    meaning.execOk c vis h e :=
  ⟨∅, MobilityMatters.Common.AtMostFaulty.empty c, fun t i _ => hfol t i,
    fun _ hi => hi.elim, fun _ _ hi => hi.elim⟩

/-- The same in a chosen view: with `F = ∅`. -/
theorem execOkG_of_follows (b : Bool) (c : ℕ)
    (vis : (w : GraphAgentInstance) → Fin w.team → Option ℕ)
    {w : GraphAgentInstance} {p : GraphAgentProgram} (h : p.agents = w.team)
    (e : Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w))
    (hfol : ∀ t i, (e.viewAs b).FollowsStep t i) :
    meaning.execOkG b c vis h e :=
  ⟨∅, MobilityMatters.Common.AtMostFaulty.empty c, fun t i _ => hfol t i,
    fun _ hi => hi.elim, fun _ _ hi => hi.elim⟩

/-- **The meaning before the walking conjunct** (until 4 Dec 2026): it drops the conjunct. -/
theorem execOk_imp_old {c : ℕ} {vis : (w : GraphAgentInstance) → Fin w.team → Option ℕ}
    {w : GraphAgentInstance} {p : GraphAgentProgram} {h : p.agents = w.team}
    {e : Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w)}
    (he : meaning.execOk c vis h e) :
    ∃ F : Set (Fin p.agents), MobilityMatters.Common.AtMostFaulty c F ∧
      (∀ t i, i ∉ F → e.FollowsStep t i) ∧
      (∀ i ∈ F, i ∉ goodTeamOf (p := p) (w := w)) := by
  obtain ⟨F, hF, hfol, hgood, -⟩ := he
  exact ⟨F, hF, hfol, hgood⟩

end MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Faults.StrongByzantine
