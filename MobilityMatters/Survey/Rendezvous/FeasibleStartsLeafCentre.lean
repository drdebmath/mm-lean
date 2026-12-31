module

public import MobilityMatters.Survey.Rendezvous.FeasibleStarts

@[expose] public section

/-!
# Non-vacuity of `model_anonymous_nonsym` and `model_anonymous_feasible` (hub task #105 (i))

On the 3-node path `pathLeafCentre` (agent `0` at the leaf `0`, agent `1` at the centre `1`; the
start nodes are not symmetric, `not_symmetricStarts_pathLeafCentre`), some algorithm is admitted
and meets, at every delay, in both new models.  A candidate: the anonymous program "at a node of
degree `1` take port `0`, otherwise stay" (no register, silent): the leaf agent reaches the centre,
where the other agent stays, whatever the wake-up rounds.

Hub task #3100 (contract #105 (3/3) (i), ruling of 8 Dec 2026 (d)).  The program is `leafProgram`
(two anonymous agents, one state, no register, silent).  On this path every active agent ends its
round at the centre (`leaf_move`): from a leaf it takes its only port, at the centre (degree `2`)
it stays.  So agent `1` never leaves the centre, and agent `0` is at the centre one round after
its wake-up round, in every delayed synchronous run (`leaf_meets`), whatever the delay; the
feasibility predicate `FeasibleRun` of `model_anonymous_feasible` is not needed.  Sources: the
feasibility condition of [Czyzowicz2012Forget] p.3 (nonsymmetric starts, every delay) and
[Pelc2019Time] Corollary 3.1 (PDF p.9), as read in `Survey/Rendezvous/FeasibleStarts.lean`.

| source | Lean | status |
|---|---|---|
| the leaf program, silent | `leafProgram`, `leafAlgorithm`, `leafProgram_silent` | DEFINED / PROVED |
| an active agent ends its round at the centre | `leaf_move`, `leaf_pos_succ` | PROVED |
| the agents meet in every delayed run | `leaf_meets` | PROVED |
| `pathLeafCentre` is a well-formed instance | `leaf_instanceOk` | PROVED |
| non-vacuity (i), [Czyzowicz2012Forget] p.3 reading | `nonsym_solves_pathLeafCentre` | PROVED |
| non-vacuity (i), [Pelc2019Time] Cor 3.1 reading | `feasible_solves_pathLeafCentre` | PROVED |
-/

namespace MobilityMatters.Survey.Rendezvous.FeasibleStartsLeafCentre

open MobilityMatters.Formalization
open MobilityMatters.Survey.Rendezvous.Models
open MobilityMatters.Survey.Rendezvous.FeasibleStarts

open MobilityMatters.Assemble.GraphAgents MobilityMatters.Graphs.AgentsRound in
/-- **The leaf program**: two anonymous agents, one state, no register, silent; at a node of
degree `1` the agent takes the port `0`, otherwise it stays. -/
def leafProgram : GraphAgentProgram where
  agents := 2
  hagents := by decide
  states := 1
  hstates := le_rfl
  dataStates := 1
  hdata := le_rfl
  init := 0
  initLight := fun _ => ⟨⟨none, 0⟩, none, ()⟩
  compute := fun D s snap =>
    (s, snap.own,
      if snap.degree = 1 then (if h : 0 < D then AgentAct.leave ⟨0, h⟩ else AgentAct.stay)
      else AgentAct.stay)

open MobilityMatters.Assemble.GraphAgents in
/-- The leaf program, with an output channel that produces nothing. -/
def leafAlgorithm : GraphAgentAlgorithm where
  program := leafProgram
  output := fun _ => ⟨fun _ _ => ⟨none, none, none, none⟩⟩

open MobilityMatters.Assemble.GraphAgents in
/-- The leaf program does not read the co-located agents. -/
theorem leafProgram_silent : leafProgram.Silent := fun _ _ _ => rfl

open MobilityMatters.Assemble.GraphAgents in
/-- **On the 3-node path every active agent ends its round at the centre `1`**: from a leaf it
takes its only port, to the centre; at the centre (degree `2`) it stays. -/
theorem leaf_move (adv : (graphAgentSystem pathLeafCentre leafProgram).Adv)
    (pos : Fin leafProgram.agents →
      (graphAgentSystem pathLeafCentre leafProgram).Pos ×
        (graphAgentSystem pathLeafCentre leafProgram).Light)
    (s : leafProgram.stateType) (i : Fin leafProgram.agents) :
    (graphAgentSystem pathLeafCentre leafProgram).move adv pos i
      ((leafProgram.toAlgorithm pathLeafCentre).compute s
        ((graphAgentSystem pathLeafCentre leafProgram).look adv pos i)).2.2 =
      (⟨1, by decide⟩ : Fin 3) := by
  have hleaf : ∀ x : Fin 3, pathLeafCentrePortGraph.degree x = 1 →
      pathLeafCentrePortGraph.nbr x ⟨0, by decide⟩ = (⟨1, by decide⟩ : Fin 3) := by decide
  have hcentre : ∀ x : Fin 3, ¬ pathLeafCentrePortGraph.degree x = 1 →
      x = (⟨1, by decide⟩ : Fin 3) := by decide
  show (graphAgentSystem pathLeafCentre leafProgram).move adv pos i
      (if pathLeafCentrePortGraph.degree (pos i).1 = 1 then
        (if h : 0 < 2 then MobilityMatters.Graphs.AgentsRound.AgentAct.leave ⟨0, h⟩
          else MobilityMatters.Graphs.AgentsRound.AgentAct.stay)
      else MobilityMatters.Graphs.AgentsRound.AgentAct.stay) = _
  by_cases hd : pathLeafCentrePortGraph.degree (pos i).1 = 1
  · have h1 := @ite_eq_left_of_eq_true (MobilityMatters.Graphs.AgentsRound.AgentAct (Fin 2)) _
      (instDecidableEqNat _ _)
      (if h : 0 < 2 then MobilityMatters.Graphs.AgentsRound.AgentAct.leave ⟨0, h⟩
        else MobilityMatters.Graphs.AgentsRound.AgentAct.stay)
      MobilityMatters.Graphs.AgentsRound.AgentAct.stay (eq_true hd)
    -- port `0` is valid at a leaf (degree `1`), so leaving through it follows the edge
    have h2 : (graphAgentSystem pathLeafCentre leafProgram).move adv pos i
        (MobilityMatters.Graphs.AgentsRound.AgentAct.leave ⟨0, by decide⟩) =
        pathLeafCentrePortGraph.nbr (pos i).1 ⟨0, by decide⟩ :=
      ite_eq_left (show (0 : ℕ) < pathLeafCentrePortGraph.degree (pos i).1 by rw [hd]; decide)
    exact (congrArg ((graphAgentSystem pathLeafCentre leafProgram).move adv pos i) h1).trans
      (h2.trans (hleaf _ hd))
  · have h1 := @ite_eq_right_of_eq_false (MobilityMatters.Graphs.AgentsRound.AgentAct (Fin 2)) _
      (instDecidableEqNat _ _)
      (if h : 0 < 2 then MobilityMatters.Graphs.AgentsRound.AgentAct.leave ⟨0, h⟩
        else MobilityMatters.Graphs.AgentsRound.AgentAct.stay)
      MobilityMatters.Graphs.AgentsRound.AgentAct.stay (eq_false hd)
    exact (congrArg ((graphAgentSystem pathLeafCentre leafProgram).move adv pos i) h1).trans
      (hcentre _ hd)

open MobilityMatters.Assemble.GraphAgents in
/-- An active agent ends its round at the centre. -/
theorem leaf_pos_succ (e : GraphAgentExecution leafAlgorithm pathLeafCentre) (t : ℕ)
    (i : Fin leafProgram.agents) (hf : e.FollowsStep t i) (hi : i ∈ e.sched t) :
    (e.conf (t + 1) i).1.1 = (⟨1, by decide⟩ : Fin 3) :=
  ((congrArg (fun c => c.1.1) hf).trans (MobilityMatters.Common.step_active_position _ _ _ _ _
    hi)).trans (leaf_move _ _ _ _)

open MobilityMatters.Assemble.GraphAgents in
/-- **The agents meet in every delayed run**: the agent `1` starts at the centre and never leaves
it (an active agent ends its round at the centre); the agent `0` is at the centre one round after
its wake-up round. -/
theorem leaf_meets (e : GraphAgentExecution leafAlgorithm pathLeafCentre)
    (hT : MobilityMatters.Assemble.GraphAgentsDelay.IsDelayedFSync e.sched)
    (h : leafProgram.agents = pathLeafCentre.team)
    (h0 : e.conf 0 = parts_anonymous.initialConf pathLeafCentre leafProgram h)
    (hstep : ∀ t i, e.FollowsStep t i) :
    ∃ t i j, i ≠ j ∧ (e.conf t i).1.1 = (e.conf t j).1.1 := by
  obtain ⟨wake, hw⟩ := hT
  let a : Fin leafProgram.agents := ⟨0, by decide⟩
  let b : Fin leafProgram.agents := ⟨1, by decide⟩
  have hb : ∀ t, (e.conf t b).1.1 = (⟨1, by decide⟩ : Fin 3) := by
    intro t
    induction t with
    | zero => rw [h0]; rfl
    | succ t ih =>
      by_cases hi : b ∈ e.sched t
      · exact leaf_pos_succ e t b (hstep t b) hi
      · exact (congrArg (fun c => c.1.1)
          (MobilityMatters.Common.RelaxedExecution.inactive_unchanged (hstep t b) hi)).trans ih
  exact ⟨wake a + 1, a, b, Fin.ne_of_val_ne Nat.zero_ne_one,
    (leaf_pos_succ e _ a (hstep _ a) ((hw _ _).2 le_rfl)).trans (hb _).symm⟩

open MobilityMatters.Assemble.GraphAgents in
/-- `pathLeafCentre` is a well-formed instance of the anonymous variant. -/
theorem leaf_instanceOk : parts_anonymous.instanceOk axes_anonymous pathLeafCentre :=
  ⟨(by decide : 1 ≤ 2), trivial, fun _ => Nat.zero_lt_two, ⟨by decide, le_rfl, fun _ => rfl⟩, trivial,
    SimpleGraph.pathGraph_connected 2, fun _ => SimpleGraph.pathGraph_connected 2,
    fun _ _ _ huv => huv.symm, (by decide : 1 ≤ 2), ComposeFacts.finite_ok _, rfl,
    LabelSpaceOk.of_zero _ _ rfl⟩

/-- **Non-vacuity (i) of `model_anonymous_nonsym`.** -/
theorem nonsym_solves_pathLeafCentre :
    ∃ alg : model_anonymous_nonsym.Algo,
      model_anonymous_nonsym.admits alg pathLeafCentre ∧
        model_anonymous_nonsym.Solves alg pathLeafCentre := by
  refine ⟨⟨leafAlgorithm, fun _ => leafProgram_silent⟩,
    ⟨⟨rfl, leaf_instanceOk⟩, not_symmetricStarts_pathLeafCentre⟩,
    ⟨?_, not_symmetricStarts_pathLeafCentre⟩⟩
  refine ⟨rfl, ⟨fun _ => leafProgram_silent, ?_⟩,
    fun h => absurd (h : Assemble.GraphAgents.GraphAgentFamily.rendezvous = .exploration)
      (by decide), fun _ => rfl, ?_⟩
  · refine ⟨0, ?_⟩
    rintro _ ⟨r, -, rfl⟩
    exact (Assemble.GraphAgents.GraphAgentProgram.regBits_of_not_usesReg _ rfl r).le
  · intro h e hT h0 hok
    exact leaf_meets e hT h h0 hok.1

/-- **Non-vacuity (i) of `model_anonymous_feasible`.** -/
theorem feasible_solves_pathLeafCentre :
    ∃ alg : model_anonymous_feasible.Algo,
      model_anonymous_feasible.admits alg pathLeafCentre ∧
        model_anonymous_feasible.Solves alg pathLeafCentre := by
  refine ⟨⟨leafAlgorithm, fun _ => leafProgram_silent⟩, ⟨rfl, leaf_instanceOk⟩, ?_⟩
  refine ⟨rfl, ⟨fun _ => leafProgram_silent, ?_⟩,
    fun h => absurd (h : Assemble.GraphAgents.GraphAgentFamily.rendezvous = .exploration)
      (by decide), fun _ => rfl, ?_⟩
  · refine ⟨0, ?_⟩
    rintro _ ⟨r, -, rfl⟩
    exact (Assemble.GraphAgents.GraphAgentProgram.regBits_of_not_usesReg _ rfl r).le
  · intro h e hT h0 hok _
    exact leaf_meets e hT h h0 hok.1

end MobilityMatters.Survey.Rendezvous.FeasibleStartsLeafCentre
