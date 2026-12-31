module

public import MobilityMatters.Survey.Rendezvous.Models.AsyncAnonymous
public import MobilityMatters.Assemble.GraphAgents.Idle
public import MobilityMatters.Assemble.GraphAgents.ComposeFacts

@[expose] public section

/-!
D1 sanity fact ([Guilbault2011Asynchronous], Theorem 1): on the two-node path,
the anonymous program that takes port 0 once and then stays solves
`model_async_anonymous`. The first nonempty activation round gives either a node
meeting or a swap across the edge.
-/

namespace MobilityMatters.Survey.Rendezvous.AsyncAnonymousSwap

open MobilityMatters.Assemble.GraphAgents MobilityMatters.Graphs MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Survey.Rendezvous.Models MobilityMatters.Common

/-- The two-node path with one anonymous agent at each endpoint. -/
def twoNodePath : GraphAgentInstance :=
  { ComposeFacts.twoPathInstance with labels := fun _ => 0 }

/-- Take port zero once, then stay. -/
def crossingProgram : GraphAgentProgram :=
  { idleProgram 2 (by decide) with
    states := 2
    hstates := by decide
    init := 0
    compute := fun D state snap =>
      (1, snap.own, if state = 0 then
        if h : 0 < D then .leave ⟨0, h⟩ else .stay
      else .stay) }

def crossingAlgorithm : GraphAgentAlgorithm where
  program := crossingProgram
  output := fun _ => ⟨fun _ _ => ⟨none, none, none, none⟩⟩

def crossingAlgo : model_async_anonymous.Algo := ⟨crossingAlgorithm, fun _ _ _ _ => rfl⟩

theorem crossing_solves : model_async_anonymous.Solves crossingAlgo twoNodePath := by
  classical
  refine (show _ ∧ _ ∧ _ ∧ _ ∧ _ from ⟨rfl, fun _ _ _ _ => rfl,
    fun h => absurd (h : GraphAgentFamily.rendezvous = .exploration) (by decide),
    fun _ => rfl, ?_⟩)
  intro h e
  change GraphAgentExecution crossingAlgorithm twoNodePath at e
  intro hf h0 hok
  have hstep : ∀ t i, e.FollowsStep t i := hok.1
  have hsome : ∃ t : ℕ, ∃ i, i ∈ e.sched t := by
    obtain ⟨t, _, ht⟩ := (show e.sched.Fair from hf) (0 : Fin 2) 0
    exact ⟨t, (0 : Fin 2), ht⟩
  let t := Nat.find hsome
  have hat : ∃ i, i ∈ e.sched t := Nat.find_spec hsome
  have hbefore : ∀ s ≤ t, e.conf s = e.conf 0 := by
    intro s hs
    induction s with
    | zero => rfl
    | succ s ih =>
      funext i
      have hn : i ∉ e.sched s := fun hi => Nat.find_min hsome (by omega : s < t) ⟨i, hi⟩
      exact (RelaxedExecution.inactive_unchanged (hstep s i) hn).trans (congrFun (ih (by omega)) i)
  have hp (i : Fin 2) : (e.conf t i).1.1 = i := by
    rw [hbefore t le_rfl, h0]
    rfl
  have hop (i : Fin 2) (hi : i ∈ e.sched t) : (e.conf (t + 1) i).1.1 = 1 - i := by
    have moved := step_active_position (graphAgentSystem twoNodePath crossingAlgorithm.program)
      (crossingAlgorithm.program.toAlgorithm twoNodePath) (e.sched t) (e.adv t) (e.conf t) hi
    have hpstep := (congrArg (fun c => c.1.1) (hstep t i)).trans moved
    refine hpstep.trans ?_
    rw [hbefore t le_rfl, h0]
    fin_cases i <;> simp [graphAgentSystem, labelledAgentSystem, GraphAgentProgram.toAlgorithm,
      crossingAlgo, crossingAlgorithm, crossingProgram, Compose.Parts.initialConf,
      twoNodePath, ComposeFacts.twoPathInstance, ComposeFacts.twoPathPortGraph, Fin.cast]
  have stay (i : Fin 2) (hi : i ∉ e.sched t) : (e.conf (t + 1) i).1.1 = i := by
    rw [RelaxedExecution.inactive_unchanged (hstep t i) hi, hp]
  have hdistinct : (0 : Fin 2) ≠ 1 := by
    intro he
    have hval := congrArg Fin.val he
    contradiction
  by_cases hleft : (0 : Fin 2) ∈ e.sched t
  · by_cases hright : (1 : Fin 2) ∈ e.sched t
    · exact ⟨t, (0 : Fin 2), (1 : Fin 2), hdistinct, Or.inr
        ⟨(hp 0).trans (hop 1 hright).symm, (hp 1).trans (hop 0 hleft).symm⟩⟩
    · exact ⟨t + 1, (0 : Fin 2), (1 : Fin 2), hdistinct, Or.inl ((hop 0 hleft).trans (stay 1 hright).symm)⟩
  · have hright : (1 : Fin 2) ∈ e.sched t := by
      obtain ⟨i, hi⟩ := hat
      fin_cases i
      · exact (hleft hi).elim
      · exact hi
    exact ⟨t + 1, (0 : Fin 2), (1 : Fin 2), hdistinct, Or.inl ((stay 0 hleft).trans (hop 1 hright).symm)⟩

end MobilityMatters.Survey.Rendezvous.AsyncAnonymousSwap
