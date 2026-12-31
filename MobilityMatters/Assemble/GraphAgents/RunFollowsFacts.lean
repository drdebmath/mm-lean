module

public import MobilityMatters.Assemble.GraphAgentsFacts

@[expose] public section

/-!
# The good agents follow the algorithm, in a run the axes allow

Engine facts over the parts `Compose.partsOf axes goal` (`Assemble/GraphAgents/ComposeFacts.lean`):
in a run that meets `(partsOf axes goal).execOk`, a good agent follows the algorithm in every round,
whatever the fault model (none, crash, weak or strong Byzantine), in the view of its communication.
They read only `partsOf` and `faultsOf`, not any family, and were shared by the dispersion time lower
bounds (`Survey/Dispersion/RingTimeLower.lean`, `Survey/Dispersion/GridTimeLower.lean`, the latter as a
private copy); hub task 4720 (18 Dec 2026) moved them here.  The namespace
`MobilityMatters.Survey.Dispersion.RingTimeLower` is kept so that the callers are unchanged.

| source | Lean name | status |
|---|---|---|
| engine fact (legacy `Assemble.GraphAgents.ExecOk_good_follows`), any communication | `execOk_good_followsG` | PROVED |
| the same, non-global communication | `execOk_good_follows` | PROVED |
| the same, silent program, any communication | `execOk_good_follows_silent` | PROVED |
-/

namespace MobilityMatters.Survey.Dispersion.RingTimeLower

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose

/-- **The good agents follow the algorithm**, over the parts (the legacy
`Assemble.GraphAgents.ExecOk_good_follows`, restated at `partsOf axes goal`; same proof): in a run
the axes allow, a good agent follows the algorithm in every round, whatever the fault model. -/
theorem execOk_good_followsG {axes : GraphAgentAxes} {goal : GraphAgentGoal}
    {w : GraphAgentInstance} {p : GraphAgentProgram} {h : p.agents = w.team}
    {e : Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w)} (b : Bool)
    (hb : (communicationOf axes.communication).glob = b)
    (hok : (partsOf axes goal).execOk axes w h e) (i : Fin p.agents)
    (hi : i ∈ goodTeamOf (p := p) (w := w)) (t : ℕ) : (e.viewAs b).FollowsStep t i := by
  obtain ⟨hf0, -⟩ := hok
  cases b
  · have hf : (faultsOf axes.faults).execOk axes.crashes (idsOf axes.ids).visible h e :=
      cond_of_false hb hf0
    refine (viewAs_false_followsStep_iff e t i).2 ?_
    cases hfa : axes.faults with
    | none =>
      rw [hfa] at hf
      exact hf t i
    | crash =>
      rw [hfa] at hf
      obtain ⟨d, -, hgood⟩ := hf
      exact d.correct t i (fun hc => hgood i hc hi)
    | weakByzantine =>
      rw [hfa] at hf
      obtain ⟨F, -, hfol, -, hgood, -⟩ := hf
      exact hfol t i (fun hc => hgood i hc hi)
    | strongByzantine =>
      rw [hfa] at hf
      obtain ⟨F, -, hfol, hgood, -⟩ := hf
      exact hfol t i (fun hc => hgood i hc hi)
  · have hf : (faultsOf axes.faults).execOkG true axes.crashes (idsOf axes.ids).visible h e := by
      have hf1 : cond (communicationOf axes.communication).glob
          ((faultsOf axes.faults).execOkG true axes.crashes (idsOf axes.ids).visible h e)
          ((faultsOf axes.faults).execOk axes.crashes (idsOf axes.ids).visible h e) := hf0
      rw [hb] at hf1
      exact hf1
    cases hfa : axes.faults with
    | none =>
      rw [hfa] at hf
      exact hf t i
    | crash =>
      rw [hfa] at hf
      obtain ⟨d, -, hgood⟩ := hf
      exact d.correct t i (fun hc => hgood i hc hi)
    | weakByzantine =>
      rw [hfa] at hf
      obtain ⟨F, -, hfol, -, hgood, -⟩ := hf
      exact hfol t i (fun hc => hgood i hc hi)
    | strongByzantine =>
      rw [hfa] at hf
      obtain ⟨F, -, hfol, hgood, -⟩ := hf
      exact hfol t i (fun hc => hgood i hc hi)

/-- **The good agents follow the algorithm**, over the parts (the legacy
`Assemble.GraphAgents.ExecOk_good_follows`, restated at `partsOf axes goal`), for a non-global
communication (hub task 362: under `global` they follow the global step, `execOk_good_followsG`). -/
theorem execOk_good_follows {axes : GraphAgentAxes} {goal : GraphAgentGoal}
    {w : GraphAgentInstance} {p : GraphAgentProgram} {h : p.agents = w.team}
    {e : Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w)}
    (hglob : (communicationOf axes.communication).glob = false)
    (hok : (partsOf axes goal).execOk axes w h e) (i : Fin p.agents)
    (hi : i ∈ goodTeamOf (p := p) (w := w)) (t : ℕ) : e.FollowsStep t i :=
  execOk_good_followsG false hglob hok i hi t

/-- The good agents of a **silent** program follow the algorithm, whatever the communication. -/
theorem execOk_good_follows_silent {axes : GraphAgentAxes} {goal : GraphAgentGoal}
    {w : GraphAgentInstance} {p : GraphAgentProgram} {h : p.agents = w.team}
    {e : Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w)} (hp : p.Silent)
    (hok : (partsOf axes goal).execOk axes w h e) (i : Fin p.agents)
    (hi : i ∈ goodTeamOf (p := p) (w := w)) (t : ℕ) : e.FollowsStep t i :=
  (viewAs_followsStep_of_silent hp _ e t i).1 (execOk_good_followsG _ rfl hok i hi t)

end MobilityMatters.Survey.Dispersion.RingTimeLower
