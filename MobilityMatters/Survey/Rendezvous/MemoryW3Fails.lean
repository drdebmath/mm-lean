module

public import MobilityMatters.Assemble.GraphAgents.RendezvousMemory
public import MobilityMatters.Survey.Rendezvous.FeasibleStartsTrees

@[expose] public section

/-!
# The W3 program does not solve `model_deg3` (hub task #103, subtask #3107, sanity fact)

Audit #880 W3: on the `n`-node path (`n ≥ 7`) with starts at the nodes 1 and 3, ports 0 pointing to
node 2, the 2-state program "take port 0 once, then stay" meets, so a *per-instance* memory lower
bound is false.  The class reading of `RendezvousMemory` quantifies over the algorithms that meet in
**every** admitted instance (`NeedsOmegaE`), so W3 is a counterexample to `lb0_memory` only if this
program meets everywhere.  It does not: e.g. on `FeasibleStarts.pathLeafCentre` (3-node path, agents
at the leaf `0` and the centre `1`, port 0 of the centre to node 0, `D = 2`, admitted by
`model_deg3`) the two agents swap in round 0 and then stay apart forever, in the synchronous run.

| source | Lean | status |
|---|---|---|
| the W3 program | `w3Program`, `w3Algorithm`, `w3Program_silent`, `w3Alg` | DEFINED |
| W3 is not a counterexample to the class reading | `w3_not_solves_all` | PROVED (`#print axioms`: propext, Classical.choice, Quot.sound) |
-/

namespace MobilityMatters.Survey.Rendezvous.MemoryW3Fails

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.RendezvousMemory

open MobilityMatters.Graphs.AgentsRound in
/-- **The W3 program** (#880 W3): two anonymous agents, two states, no register, silent; in the
state `0` the agent takes the port `0` and moves to the state `1`, where it stays forever. -/
def w3Program : GraphAgentProgram where
  agents := 2
  hagents := by decide
  states := 2
  hstates := by decide
  dataStates := 1
  hdata := le_rfl
  init := 0
  initLight := fun _ => ⟨⟨none, 0⟩, none, ()⟩
  compute := fun D s snap =>
    if s = 0 then (1, snap.own, if h : 0 < D then AgentAct.leave ⟨0, h⟩ else AgentAct.stay)
    else (s, snap.own, AgentAct.stay)

/-- The W3 program, with an output channel that produces nothing. -/
def w3Algorithm : GraphAgentAlgorithm where
  program := w3Program
  output := fun _ => ⟨fun _ _ => ⟨none, none, none, none⟩⟩

/-- The W3 program does not read the co-located agents. -/
theorem w3Program_silent : w3Program.Silent := fun _ _ _ => rfl

/-- The W3 program as an algorithm of `model_deg3`. -/
def w3Alg : model_deg3.Algo := ⟨w3Algorithm, fun _ => w3Program_silent⟩

open MobilityMatters.Survey.Rendezvous.FeasibleStarts in
/-- The environment of every round of the witness run: empty whiteboards. -/
noncomputable def w3Env : (graphAgentSystem pathLeafCentre w3Program).Adv := ⟨fun _ => 0, ()⟩

open MobilityMatters.Survey.Rendezvous.FeasibleStarts in
/-- The configurations of the synchronous run of W3 on `pathLeafCentre`. -/
noncomputable def w3Conf :
    ℕ → MobilityMatters.Common.Configuration (graphAgentSystem pathLeafCentre w3Program)
      w3Program.stateType
  | 0 => MobilityMatters.Survey.Rendezvous.Models.parts_anonymous_trees_simultaneous.initialConf
      pathLeafCentre w3Program rfl
  | t + 1 => MobilityMatters.Common.step _ (w3Program.toAlgorithm pathLeafCentre) Set.univ w3Env
      (w3Conf t)

open MobilityMatters.Survey.Rendezvous.FeasibleStarts in
/-- The synchronous run of W3 on `pathLeafCentre`. -/
noncomputable def w3Exec : GraphAgentExecution w3Algorithm pathLeafCentre where
  conf := w3Conf
  sched := fun _ => Set.univ
  adv := fun _ => w3Env

open MobilityMatters.Survey.Rendezvous.FeasibleStarts in
/-- One synchronous round of W3 on `pathLeafCentre`: in the state `0` the agent takes the port `0`. -/
theorem w3_move_zero (c : MobilityMatters.Common.Configuration
      (graphAgentSystem pathLeafCentre w3Program) w3Program.stateType) (i : Fin w3Program.agents)
    (h : Fin.val ((c i).2 : Fin w3Program.states) = 0) :
    (MobilityMatters.Common.step _ (w3Program.toAlgorithm pathLeafCentre) Set.univ w3Env c i).1.1 =
      pathLeafCentrePortGraph.nbr (c i).1.1 ⟨0, by decide⟩ := by
  -- port `0` is a port of every node of the 3-node path (all degrees are at least 1)
  have hdeg : ∀ x : Fin 3, 0 < pathLeafCentrePortGraph.degree x := by decide
  rw [MobilityMatters.Common.step_active_position _ _ _ _ _ (Set.mem_univ i)]
  generalize (c i).2 = s at h
  match s, h with
  | ⟨0, _⟩, _ => exact ite_eq_left (hdeg (c i).1.1)

open MobilityMatters.Survey.Rendezvous.FeasibleStarts in
/-- One synchronous round of W3 on `pathLeafCentre`: in the state `1` the agent stays. -/
theorem w3_move_one (c : MobilityMatters.Common.Configuration
      (graphAgentSystem pathLeafCentre w3Program) w3Program.stateType) (i : Fin w3Program.agents)
    (h : Fin.val ((c i).2 : Fin w3Program.states) = 1) :
    (MobilityMatters.Common.step _ (w3Program.toAlgorithm pathLeafCentre) Set.univ w3Env c i).1.1 =
      (c i).1.1 := by
  rw [MobilityMatters.Common.step_active_position _ _ _ _ _ (Set.mem_univ i)]
  generalize (c i).2 = s at h
  match s, h with
  | ⟨1, _⟩, _ => rfl

open MobilityMatters.Survey.Rendezvous.FeasibleStarts in
/-- After one round every agent of W3 is in the state `1`. -/
theorem w3_state (c : MobilityMatters.Common.Configuration (graphAgentSystem pathLeafCentre w3Program)
      w3Program.stateType) (i : Fin w3Program.agents) :
    Fin.val ((MobilityMatters.Common.step _ (w3Program.toAlgorithm pathLeafCentre) Set.univ w3Env
      c i).2 : Fin w3Program.states) = 1 := by
  rw [MobilityMatters.Common.step_active _ _ _ _ _ (Set.mem_univ i)]
  generalize (c i).2 = s
  match s with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

open MobilityMatters.Survey.Rendezvous.FeasibleStarts in
/-- The positions of the run: the start nodes `0`, `1` at round `0`, swapped from round `1` on. -/
theorem w3_pos (t : ℕ) (i : Fin w3Program.agents) :
    ((w3Conf t i).1.1 : Fin 3).val = if t = 0 then i.val else 1 - i.val := by
  induction t with
  | zero => rfl
  | succ t ih =>
    show ((MobilityMatters.Common.step _ (w3Program.toAlgorithm pathLeafCentre) Set.univ w3Env
      (w3Conf t) i).1.1 : Fin 3).val = _
    cases t with
    | zero =>
      refine (congrArg Fin.val (w3_move_zero (w3Conf 0) i rfl)).trans ?_
      match i with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
    | succ t =>
      exact (congrArg Fin.val (w3_move_one (w3Conf (t + 1)) i (w3_state (w3Conf t) i))).trans ih

/-- **W3 is not a counterexample to `lb0_memory`**: the W3 program does not meet in every instance
`model_deg3` admits. -/
theorem w3_not_solves_all :
    ¬ ∀ w : model_deg3.World, model_deg3.admits w3Alg w → model_deg3.Solves w3Alg w := by
  intro hall
  have hadm : model_deg3.admits w3Alg
      MobilityMatters.Survey.Rendezvous.FeasibleStarts.pathLeafCentre :=
    ⟨⟨⟨rfl, MobilityMatters.Survey.Rendezvous.FeasibleStartsTrees.trees_instanceOk⟩,
      MobilityMatters.Survey.Rendezvous.FeasibleStartsTrees.not_perfectlySymmetrizable_pathLeafCentre⟩,
      by decide⟩
  have hS := hall _ hadm
  obtain ⟨t, i, j, hij, hpos⟩ := hS.1.1.2.2.2.2 rfl w3Exec (fun _ => rfl) rfl
    ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun h => absurd h (by decide)⟩
  have hi := w3_pos t i
  have hj := w3_pos t j
  have hv : ((w3Conf t i).1.1 : Fin 3).val = ((w3Conf t j).1.1 : Fin 3).val :=
    congrArg Fin.val hpos
  have hi2 : i.val < 2 := i.isLt
  have hj2 : j.val < 2 := j.isLt
  apply hij
  apply Fin.ext
  by_cases ht : t = 0
  · rw [ite_eq_left ht] at hi hj
    omega
  · rw [ite_eq_right ht] at hi hj
    omega

end MobilityMatters.Survey.Rendezvous.MemoryW3Fails
