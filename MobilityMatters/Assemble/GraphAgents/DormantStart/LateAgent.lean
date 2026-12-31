module

public import MobilityMatters.Assemble.GraphAgents.DormantStart
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.None
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Faults.None
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeMemory.None
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Timing.Sync
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Termination.Return
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.None
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Start.Delay
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.GatheringGraphs.Goal
public import MobilityMatters.Survey.GatheringGraphs.Models.Anonymous
public import MobilityMatters.Survey.GatheringGraphs.Models.Homonymous
public import MobilityMatters.Survey.GatheringGraphs.Models.Labelled

@[expose] public section

/-!
# (d) A program that ignores the delay fails in the dormant reading (hub task #1643, subtask)

Contract #1643 (d), approved by the coordinator ruling of 9 Dec 2026: some program gathers on
`path3Instance` in the simultaneous model (`composeU`, timing `IsFSync`) and does not gather it over
the wake runs (`composeUW`). Intended program: degree 1 -> leave by port 0 forever; degree 2 ->
stay. Simultaneous start: A reaches node 1 in round 1, where B waits. Wake run: B awake from round
0, A never woken; B waits at node 1 and A stays at node 0 (a dormant agent does not move), so they
are never co-located, `WokenByVisit` holds, and they never gather. The ruling: an engine run is
required (a trajectory witness alone does not close (d)); this is the engine witness #107's F4
left NOT FORMALISED. One generic lemma over `Parts`, instantiated by name for the three
gathering-graphs variants, at the generated `model_X` and its dormant twin.

The dormant twins of the generated models (generator patch of #1643): `model_anonymous_dormant` and
`model_labelled_dormant` are `composeTStart axes_X familyGoal false parts_X`; `model_homonymous`
is `withAdvice (composeArbitraryT …)`, so `model_homonymous_dormant` is
`withAdvice (composeArbitraryTStart axes_homonymous familyGoal false parts_homonymous)`. The witness
instance `path3Instance` (labels `1, 2`) is admitted by all three (`path3_instanceOk`,
`path3_arbitraryInstanceOk` in `DormantStart.lean`) -- except `model_anonymous`, whose label space `.team` needs
the twin `path3InstanceAnon` (labels `0, 1`, label bound `0`, `path3Anon_instanceOk`).

Sources: [Dieudonne2016Anonymous] p.2, [Devismes2026Homonymous] p.2-3, [Bouchard2023Chatter] p.2
l.80-98 (the adversary wakes some agents at rounds of its choice; a dormant agent does nothing and
is woken by the first agent that visits its starting node). Waking only B and never A is one of the
adversary's choices: A's node is never visited.

**The engine run** `lateDormantRun X` (not a trajectory): `conf t` is the engine's step
(`Common.step`, active set `{B}`, whiteboards `0`) iterated `t` times from `X.initialConf`,
`sched t = {B}`, `adv t` the empty whiteboards. Checked: `NoFaults` (`FollowsStep` for both agents,
`lateDormantRun_noFaults`), `WakeRun` (`IsWakeSchedule` since the schedule is constant,
`WokenByVisit` vacuous since A stays at node `0` and B at node `1`, `GoodWoken` by B:
`lateDormantRun_wakeRun`), the node-memory, start and black-hole guards of `Parts.execOk`, and the
gathering read fails (`lateDormantRun_posA`, `lateDormantRun_posB`). On the simultaneous side every
admitted run is fully synchronous (`IsFSync`), A moves to node `1` in round `0` and B stays, so the
agents are together in round `1`.

| contract item | Lean name | status |
|---|---|---|
| program | `lateAct`, `lateUniform` (silent, one state, no register) | definition |
| engine run of the dormant side | `lateDormantRun`, `lateDormantRun_noFaults`, `lateDormantRun_wakeRun`, `lateDormantRun_posA`, `lateDormantRun_posB` | PROVED |
| (d) generic over `Parts` | `path3_late_agent` | PROVED |
| (d) `homonymous` | `dormant_late_agent_homonymous` | PROVED |
| (d) `labelled` | `dormant_late_agent_labelled` | PROVED |
| (d) generic over `Parts`, twin instance | `path3Anon_late_agent` (with the run `lateDormantRunAnon` and its lemmas, copies typed at `path3InstanceAnon`) | PROVED |
| (d) `anonymous` | `dormant_late_agent_anonymous` (over `path3InstanceAnon`, restub of 9 Dec 2026; over `path3Instance` the statement is false, `late_anonymous_not_admits_path3`) | PROVED |
-/

namespace MobilityMatters.Assemble.GraphAgents.Compose

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.GatheringGraphs.Models

noncomputable section

/-- The act of the late-agent program: leave by port `0` at degree `1`, stay otherwise. -/
def lateAct (D : ℕ) (deg : ℕ) : MobilityMatters.Graphs.AgentsRound.AgentAct (Fin D) :=
  if deg = 1 then (if h : 0 < D then .leave ⟨0, h⟩ else .stay) else .stay

/-- **The program of (d)**: one state; degree `1` -> leave by port `0`; degree `2` -> stay; the own
memory is kept, so a staying step is a fixed point. It ignores labels and the delay. -/
def lateUniform : GraphUniformProgram where
  states := 1
  hstates := le_rfl
  dataStates := 1
  hdata := le_rfl
  init := 0
  initLight := fun _ => ⟨⟨none, 0⟩, none, ()⟩
  compute := fun D _ v => (0, v.own, lateAct D v.degree)
  output := fun _ => ⟨fun _ _ => ⟨none, none, none, none⟩⟩

/-- The late-agent program is silent: every step of `lateUniform` leaves the data state and the
register unchanged (`rfl`). It supplies the `uniformAdmissible` witness and the silence hypothesis
of `runProgram_silent` in `path3_late_agent` and `path3Anon_late_agent`. -/
theorem lateUniform_silent : lateUniform.Silent := fun _ _ _ => rfl

/-- The program run by the team of `path3Instance`. -/
abbrev lateGP : GraphAgentProgram := lateUniform.runProgram path3Instance.team

/-- The runs of the program on `path3Instance`. -/
abbrev LateE : Type :=
  Common.RelaxedExecution (graphAgentSystem path3Instance lateGP) (lateGP.toAlgorithm path3Instance)

def lateV0 : Fin path3Instance.n := ⟨0, by decide⟩
def lateV1 : Fin path3Instance.n := ⟨1, by decide⟩
def lateA : Fin lateGP.agents := ⟨0, by decide⟩
def lateB : Fin lateGP.agents := ⟨1, by decide⟩

/-- The team of `lateGP` has exactly two agents, `lateA` (index `0`) and `lateB` (index `1`). Used for
the case splits on agents in `lateDormantRun_wakeRun` and `path3_late_agent`. -/
theorem late_agents (i : Fin lateGP.agents) : i = lateA ∨ i = lateB := by
  have hi : i.val < 2 := i.isLt
  by_cases h : i.val = 0
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Fin.ext (show i.val = 1 by omega))

/-- An active agent at node `0` (degree `1`) moves to node `1`. -/
theorem late_step_v0 (e : LateE) {t : ℕ} {i : Fin lateGP.agents}
    (hf : e.FollowsStep t i) (hi : i ∈ e.sched t) (hp : agentPosition e t i = lateV0) :
    agentPosition e (t + 1) i = lateV1 := by
  unfold agentPosition at hp ⊢
  rw [hf, Common.step_active_position _ _ _ _ _ hi]
  show (graphAgentSystem path3Instance lateGP).move _ _ i
    (lateAct 2 (path3PortGraph.degree (e.conf t i).1.1)) = _
  have hd : path3PortGraph.degree (e.conf t i).1.1 = 1 := by rw [hp]; decide
  unfold lateAct
  rw [ite_eq_left_of_eq_true _ _ (eq_true hd), dite_eq_left_of_eq_true (eq_true (by decide : 0 < 2))]
  refine (if_pos (show 0 < path3PortGraph.degree (e.conf t i).1.1 by omega)).trans ?_
  show path3PortGraph.nbr (e.conf t i).1.1 ⟨0, _⟩ = _
  rw [hp]
  rfl

/-- An active agent at node `1` (degree `2`) stays. -/
theorem late_step_v1 (e : LateE) {t : ℕ} {i : Fin lateGP.agents}
    (hf : e.FollowsStep t i) (hi : i ∈ e.sched t) (hp : agentPosition e t i = lateV1) :
    agentPosition e (t + 1) i = lateV1 := by
  unfold agentPosition at hp ⊢
  rw [hf, Common.step_active_position _ _ _ _ _ hi]
  show (graphAgentSystem path3Instance lateGP).move _ _ i
    (lateAct 2 (path3PortGraph.degree (e.conf t i).1.1)) = _
  have hd : path3PortGraph.degree (e.conf t i).1.1 ≠ 1 := by rw [hp]; decide
  unfold lateAct
  rw [ite_eq_right_of_eq_false _ _ (eq_false hd)]
  exact hp

/-- An inactive agent that follows the step stays where it is. -/
theorem late_step_inactive (e : LateE) {t : ℕ} {i : Fin lateGP.agents}
    (hf : e.FollowsStep t i) (hi : i ∉ e.sched t) :
    agentPosition e (t + 1) i = agentPosition e t i := by
  unfold agentPosition
  rw [Common.RelaxedExecution.inactive_unchanged hf hi]

/-- One round of the dormant witness run: only B (agent `1`) is active, whiteboards `0`. -/
def lateDormantStep :
    Common.Configuration (graphAgentSystem path3Instance lateGP) lateGP.stateType →
      Common.Configuration (graphAgentSystem path3Instance lateGP) lateGP.stateType :=
  Common.step (graphAgentSystem path3Instance lateGP) (lateGP.toAlgorithm path3Instance)
    {lateB} ⟨fun _ => 0, ()⟩

/-- **The engine run of (d)**: the engine's step iterated from the initial configuration of the
parts, `sched t = {B}` for every `t` (A is never woken), whiteboards `0`. -/
def lateDormantRun (X : Parts) : LateE where
  conf t := lateDormantStep^[t] (X.initialConf path3Instance lateGP rfl)
  sched _ := {lateB}
  adv _ := ⟨fun _ => 0, ()⟩

/-- In `lateDormantRun X` every agent follows the engine step at every round: the configuration at
`t + 1` is `lateDormantStep` applied to the one at `t`. Used for `lateDormantRun_noFaults` and the
position lemmas `lateDormantRun_posA` and `lateDormantRun_posB`. -/
theorem lateDormantRun_follows (X : Parts) (t : ℕ) (i : Fin lateGP.agents) :
    (lateDormantRun X).FollowsStep t i := by
  unfold Common.RelaxedExecution.FollowsStep
  show (lateDormantStep^[t + 1] (X.initialConf path3Instance lateGP rfl)) i =
    lateDormantStep (lateDormantStep^[t] (X.initialConf path3Instance lateGP rfl)) i
  rw [Function.iterate_succ_apply']

/-- The dormant witness run has no faults: `FollowsStep` holds for every agent and round. This is the
fault guard of `Parts.execOk` discharged in `path3_late_agent`. -/
theorem lateDormantRun_noFaults (X : Parts) : Common.NoFaults (lateDormantRun X) :=
  fun t i => lateDormantRun_follows X t i

/-- **A never moves** (it is never woken, so it does not act). -/
theorem lateDormantRun_posA (X : Parts) (t : ℕ) :
    agentPosition (lateDormantRun X) t lateA = lateV0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [late_step_inactive _ (lateDormantRun_follows X t lateA)
      (show lateA ∉ ({lateB} : Set (Fin lateGP.agents)) by
        rw [Set.mem_singleton_iff]; decide)]
    exact ih

/-- **B waits at node `1`** (it is awake and the program stays at degree `2`). -/
theorem lateDormantRun_posB (X : Parts) (t : ℕ) :
    agentPosition (lateDormantRun X) t lateB = lateV1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    exact late_step_v1 _ (lateDormantRun_follows X t lateB) (Set.mem_singleton lateB) ih

/-- **The run is a wake run**: B awake from round `0` (a wake schedule), never co-located with A
(so `WokenByVisit` holds vacuously), B good and woken. -/
theorem lateDormantRun_wakeRun (X : Parts) : WakeRun (lateDormantRun X) := by
  refine ⟨fun _ _ h => h, ?_, ⟨0, lateB, ?_, Set.mem_singleton lateB⟩⟩
  · intro t i j hij hpos
    exfalso
    rcases late_agents i with rfl | rfl <;> rcases late_agents j with rfl | rfl
    · exact hij rfl
    · rw [lateDormantRun_posA, lateDormantRun_posB] at hpos
      exact absurd (congrArg Fin.val hpos) (by decide)
    · rw [lateDormantRun_posA, lateDormantRun_posB] at hpos
      exact absurd (congrArg Fin.val hpos) (by decide)
    · exact hij rfl
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by decide⟩

/-- **(d) generic**: a program that gathers under the simultaneous start does not gather over the
wake runs (a late agent is never met by an agent that waits until it is seen). -/
theorem path3_late_agent (X : Parts) (axes : GraphAgentAxes) (goal : GraphAgentGoal)
    (hcomm : X.communication = Assumptions.Model.Communication.None.meaning)
    (hfaults : X.faults = Assumptions.Model.Faults.None.meaning)
    (hnm : X.nodeMemory = Assumptions.Model.NodeMemory.None.meaning)
    (hgoal : X.goal = Assumptions.Family.GatheringGraphs.Goal.meaning)
    (hterm : X.termination = Assumptions.Family.Termination.Return.meaning)
    (hknow : X.knowledge = Assumptions.Family.Knowledge.None.meaning)
    (htop : X.topology = Assumptions.Model.Topology.Arbitrary.meaning)
    (hstart : X.start = Assumptions.Family.Start.Delay.meaning)
    (hok : X.instanceOk axes path3Instance)
    (htiming : X.timing = Assumptions.Model.Timing.Sync.meaning) :
    ∃ u : {u : GraphUniformProgram // X.uniformAdmissible u},
      (composeU axes goal false X).admits u path3Instance ∧
        (composeU axes goal false X).Solves u path3Instance ∧
        ¬ (composeUW axes goal X).Solves u path3Instance := by
  have hlive : X.goal.live = false := by rw [hgoal]; rfl
  refine ⟨⟨lateUniform, fun _ => lateUniform_silent⟩, ⟨rfl, hok⟩, ?_, ?_⟩
  · show cond X.goal.live _ (X.graphTask axes (lateUniform.runAlgorithm path3Instance.team)
      path3Instance _)
    rw [hlive]
    refine ⟨rfl, ⟨fun hc => runProgram_silent lateUniform
        (fun _ => lateUniform_silent) _ hc, ?_⟩, ?_, fun _ => rfl, ?_⟩
    · refine ⟨0, ?_⟩
      rintro _ ⟨r, -, rfl⟩
      exact le_of_eq (GraphAgentProgram.regBits_of_not_usesReg _ rfl r)
    · intro hx
      rw [hgoal] at hx
      exact absurd hx (by decide)
    · intro h e hs h0 hx
      have hf : MobilityMatters.Schedule.IsFSync e.sched := by
        rw [htiming] at hs
        exact hs
      have hnf : Common.NoFaults e := by
        have h1 := hx.1
        rw [hcomm, hfaults] at h1
        exact h1
      have mem : ∀ t i, i ∈ e.sched t := fun t i => by rw [hf t]; exact Set.mem_univ i
      have pA : agentPosition e 0 lateA = lateV0 := by unfold agentPosition; rw [h0]; rfl
      have pB : agentPosition e 0 lateB = lateV1 := by unfold agentPosition; rw [h0]; rfl
      have qA := late_step_v0 e (hnf 0 lateA) (mem 0 lateA) pA
      have qB := late_step_v1 e (hnf 0 lateB) (mem 0 lateB) pB
      unfold Parts.read
      rw [hgoal, hterm]
      show ∃ T v, ∀ a ∈ goodTeamOf (p := lateGP) (w := path3Instance),
        agentPosition e T a = v ∧ True
      refine ⟨0 + 1, lateV1, fun i _ => ⟨?_, trivial⟩⟩
      rcases late_agents i with rfl | rfl
      · exact qA
      · exact qB
  · intro hS
    obtain ⟨-, -, -, -, hall⟩ := hS
    have hexec : X.execOk axes path3Instance (rfl : lateGP.agents = path3Instance.team)
        (lateDormantRun X) := by
      refine ⟨?_, fun _ _ _ => rfl, fun _ => ?_, fun hb => ?_⟩
      · rw [hcomm, hfaults]
        exact lateDormantRun_noFaults X
      · rename_i hsim
        rw [hstart] at hsim
        exact absurd hsim (by decide)
      · rw [hgoal] at hb
        exact absurd hb (by decide)
    have hr := hall rfl (lateDormantRun X) (lateDormantRun_wakeRun X) rfl hexec
    unfold Parts.read at hr
    rw [hgoal, hterm] at hr
    obtain ⟨T, v, hT⟩ := (hr : ∃ T v, ∀ a ∈ goodTeamOf (p := lateGP) (w := path3Instance),
      agentPosition (lateDormantRun X) T a = v ∧ True)
    have hA : lateA ∈ goodTeamOf (p := lateGP) (w := path3Instance) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, by decide⟩
    have hB : lateB ∈ goodTeamOf (p := lateGP) (w := path3Instance) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, by decide⟩
    have h01 : lateV0 = lateV1 :=
      (lateDormantRun_posA X T).symm.trans
        (((hT _ hA).1).trans (((hT _ hB).1).symm.trans (lateDormantRun_posB X T)))
    exact absurd (congrArg Fin.val h01) (by decide)

/-! ## The same witness over the twin instance `path3InstanceAnon` (labels `0, 1`, label bound `0`)

Copies of the run lemmas above, typed at `path3InstanceAnon`; the program never reads labels. -/

/-- The program run by the team of `path3InstanceAnon`. -/
abbrev lateGPAnon : GraphAgentProgram := lateUniform.runProgram path3InstanceAnon.team

/-- The runs of the program on `path3InstanceAnon`. -/
abbrev LateEAnon : Type :=
  Common.RelaxedExecution (graphAgentSystem path3InstanceAnon lateGPAnon) (lateGPAnon.toAlgorithm path3InstanceAnon)

def lateV0Anon : Fin path3InstanceAnon.n := ⟨0, by decide⟩
def lateV1Anon : Fin path3InstanceAnon.n := ⟨1, by decide⟩
def lateAAnon : Fin lateGPAnon.agents := ⟨0, by decide⟩
def lateBAnon : Fin lateGPAnon.agents := ⟨1, by decide⟩

/-- The team of `lateGPAnon` has exactly two agents, `lateAAnon` (index `0`) and `lateBAnon` (index
`1`). Twin of `late_agents` over `path3InstanceAnon`; used in `lateDormantRunAnon_wakeRun` and
`path3Anon_late_agent`. -/
theorem late_agentsAnon (i : Fin lateGPAnon.agents) : i = lateAAnon ∨ i = lateBAnon := by
  have hi : i.val < 2 := i.isLt
  by_cases h : i.val = 0
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Fin.ext (show i.val = 1 by omega))

/-- An active agent at node `0` (degree `1`) moves to node `1`. -/
theorem late_stepAnon_v0 (e : LateEAnon) {t : ℕ} {i : Fin lateGPAnon.agents}
    (hf : e.FollowsStep t i) (hi : i ∈ e.sched t) (hp : agentPosition e t i = lateV0Anon) :
    agentPosition e (t + 1) i = lateV1Anon := by
  unfold agentPosition at hp ⊢
  rw [hf, Common.step_active_position _ _ _ _ _ hi]
  show (graphAgentSystem path3InstanceAnon lateGPAnon).move _ _ i
    (lateAct 2 (path3PortGraph.degree (e.conf t i).1.1)) = _
  have hd : path3PortGraph.degree (e.conf t i).1.1 = 1 := by rw [hp]; decide
  unfold lateAct
  rw [ite_eq_left_of_eq_true _ _ (eq_true hd), dite_eq_left_of_eq_true (eq_true (by decide : 0 < 2))]
  refine (if_pos (show 0 < path3PortGraph.degree (e.conf t i).1.1 by omega)).trans ?_
  show path3PortGraph.nbr (e.conf t i).1.1 ⟨0, _⟩ = _
  rw [hp]
  rfl

/-- An active agent at node `1` (degree `2`) stays. -/
theorem late_stepAnon_v1 (e : LateEAnon) {t : ℕ} {i : Fin lateGPAnon.agents}
    (hf : e.FollowsStep t i) (hi : i ∈ e.sched t) (hp : agentPosition e t i = lateV1Anon) :
    agentPosition e (t + 1) i = lateV1Anon := by
  unfold agentPosition at hp ⊢
  rw [hf, Common.step_active_position _ _ _ _ _ hi]
  show (graphAgentSystem path3InstanceAnon lateGPAnon).move _ _ i
    (lateAct 2 (path3PortGraph.degree (e.conf t i).1.1)) = _
  have hd : path3PortGraph.degree (e.conf t i).1.1 ≠ 1 := by rw [hp]; decide
  unfold lateAct
  rw [ite_eq_right_of_eq_false _ _ (eq_false hd)]
  exact hp

/-- An inactive agent that follows the step stays where it is. -/
theorem late_stepAnon_inactive (e : LateEAnon) {t : ℕ} {i : Fin lateGPAnon.agents}
    (hf : e.FollowsStep t i) (hi : i ∉ e.sched t) :
    agentPosition e (t + 1) i = agentPosition e t i := by
  unfold agentPosition
  rw [Common.RelaxedExecution.inactive_unchanged hf hi]

/-- One round of the dormant witness run: only B (agent `1`) is active, whiteboards `0`. -/
def lateDormantStepAnon :
    Common.Configuration (graphAgentSystem path3InstanceAnon lateGPAnon) lateGPAnon.stateType →
      Common.Configuration (graphAgentSystem path3InstanceAnon lateGPAnon) lateGPAnon.stateType :=
  Common.step (graphAgentSystem path3InstanceAnon lateGPAnon) (lateGPAnon.toAlgorithm path3InstanceAnon)
    {lateBAnon} ⟨fun _ => 0, ()⟩

/-- **The engine run of (d)**: the engine's step iterated from the initial configuration of the
parts, `sched t = {B}` for every `t` (A is never woken), whiteboards `0`. -/
def lateDormantRunAnon (X : Parts) : LateEAnon where
  conf t := lateDormantStepAnon^[t] (X.initialConf path3InstanceAnon lateGPAnon rfl)
  sched _ := {lateBAnon}
  adv _ := ⟨fun _ => 0, ()⟩

/-- In `lateDormantRunAnon X` every agent follows the engine step at every round. Twin of
`lateDormantRun_follows` over `path3InstanceAnon`; used for `lateDormantRunAnon_noFaults` and the
position lemmas `lateDormantRunAnon_posA` and `lateDormantRunAnon_posB`. -/
theorem lateDormantRunAnon_follows (X : Parts) (t : ℕ) (i : Fin lateGPAnon.agents) :
    (lateDormantRunAnon X).FollowsStep t i := by
  unfold Common.RelaxedExecution.FollowsStep
  show (lateDormantStepAnon^[t + 1] (X.initialConf path3InstanceAnon lateGPAnon rfl)) i =
    lateDormantStepAnon (lateDormantStepAnon^[t] (X.initialConf path3InstanceAnon lateGPAnon rfl)) i
  rw [Function.iterate_succ_apply']

/-- The dormant witness run over `path3InstanceAnon` has no faults. Twin of `lateDormantRun_noFaults`;
the fault guard of `Parts.execOk` discharged in `path3Anon_late_agent`. -/
theorem lateDormantRunAnon_noFaults (X : Parts) : Common.NoFaults (lateDormantRunAnon X) :=
  fun t i => lateDormantRunAnon_follows X t i

/-- **A never moves** (it is never woken, so it does not act). -/
theorem lateDormantRunAnon_posA (X : Parts) (t : ℕ) :
    agentPosition (lateDormantRunAnon X) t lateAAnon = lateV0Anon := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [late_stepAnon_inactive _ (lateDormantRunAnon_follows X t lateAAnon)
      (show lateAAnon ∉ ({lateBAnon} : Set (Fin lateGPAnon.agents)) by
        rw [Set.mem_singleton_iff]; decide)]
    exact ih

/-- **B waits at node `1`** (it is awake and the program stays at degree `2`). -/
theorem lateDormantRunAnon_posB (X : Parts) (t : ℕ) :
    agentPosition (lateDormantRunAnon X) t lateBAnon = lateV1Anon := by
  induction t with
  | zero => rfl
  | succ t ih =>
    exact late_stepAnon_v1 _ (lateDormantRunAnon_follows X t lateBAnon) (Set.mem_singleton lateBAnon) ih

/-- **The run is a wake run**: B awake from round `0` (a wake schedule), never co-located with A
(so `WokenByVisit` holds vacuously), B good and woken. -/
theorem lateDormantRunAnon_wakeRun (X : Parts) : WakeRun (lateDormantRunAnon X) := by
  refine ⟨fun _ _ h => h, ?_, ⟨0, lateBAnon, ?_, Set.mem_singleton lateBAnon⟩⟩
  · intro t i j hij hpos
    exfalso
    rcases late_agentsAnon i with rfl | rfl <;> rcases late_agentsAnon j with rfl | rfl
    · exact hij rfl
    · rw [lateDormantRunAnon_posA, lateDormantRunAnon_posB] at hpos
      exact absurd (congrArg Fin.val hpos) (by decide)
    · rw [lateDormantRunAnon_posA, lateDormantRunAnon_posB] at hpos
      exact absurd (congrArg Fin.val hpos) (by decide)
    · exact hij rfl
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by decide⟩

/-- **(d) generic**: a program that gathers under the simultaneous start does not gather over the
wake runs (a late agent is never met by an agent that waits until it is seen). -/
theorem path3Anon_late_agent (X : Parts) (axes : GraphAgentAxes) (goal : GraphAgentGoal)
    (hcomm : X.communication = Assumptions.Model.Communication.None.meaning)
    (hfaults : X.faults = Assumptions.Model.Faults.None.meaning)
    (_hnm : X.nodeMemory = Assumptions.Model.NodeMemory.None.meaning)
    (hgoal : X.goal = Assumptions.Family.GatheringGraphs.Goal.meaning)
    (hterm : X.termination = Assumptions.Family.Termination.Return.meaning)
    (_hknow : X.knowledge = Assumptions.Family.Knowledge.None.meaning)
    (_htop : X.topology = Assumptions.Model.Topology.Arbitrary.meaning)
    (hstart : X.start = Assumptions.Family.Start.Delay.meaning)
    (hok : X.instanceOk axes path3InstanceAnon)
    (htiming : X.timing = Assumptions.Model.Timing.Sync.meaning) :
    ∃ u : {u : GraphUniformProgram // X.uniformAdmissible u},
      (composeU axes goal false X).admits u path3InstanceAnon ∧
        (composeU axes goal false X).Solves u path3InstanceAnon ∧
        ¬ (composeUW axes goal X).Solves u path3InstanceAnon := by
  have hlive : X.goal.live = false := by rw [hgoal]; rfl
  refine ⟨⟨lateUniform, fun _ => lateUniform_silent⟩, ⟨rfl, hok⟩, ?_, ?_⟩
  · show cond X.goal.live _ (X.graphTask axes (lateUniform.runAlgorithm path3InstanceAnon.team)
      path3InstanceAnon _)
    rw [hlive]
    refine ⟨rfl, ⟨fun hc => runProgram_silent lateUniform
        (fun _ => lateUniform_silent) _ hc, ?_⟩, ?_, fun _ => rfl, ?_⟩
    · refine ⟨0, ?_⟩
      rintro _ ⟨r, -, rfl⟩
      exact le_of_eq (GraphAgentProgram.regBits_of_not_usesReg _ rfl r)
    · intro hx
      rw [hgoal] at hx
      exact absurd hx (by decide)
    · intro h e hs h0 hx
      have hf : MobilityMatters.Schedule.IsFSync e.sched := by
        rw [htiming] at hs
        exact hs
      have hnf : Common.NoFaults e := by
        have h1 := hx.1
        rw [hcomm, hfaults] at h1
        exact h1
      have mem : ∀ t i, i ∈ e.sched t := fun t i => by rw [hf t]; exact Set.mem_univ i
      have pA : agentPosition e 0 lateAAnon = lateV0Anon := by unfold agentPosition; rw [h0]; rfl
      have pB : agentPosition e 0 lateBAnon = lateV1Anon := by unfold agentPosition; rw [h0]; rfl
      have qA := late_stepAnon_v0 e (hnf 0 lateAAnon) (mem 0 lateAAnon) pA
      have qB := late_stepAnon_v1 e (hnf 0 lateBAnon) (mem 0 lateBAnon) pB
      unfold Parts.read
      rw [hgoal, hterm]
      show ∃ T v, ∀ a ∈ goodTeamOf (p := lateGPAnon) (w := path3InstanceAnon),
        agentPosition e T a = v ∧ True
      refine ⟨0 + 1, lateV1Anon, fun i _ => ⟨?_, trivial⟩⟩
      rcases late_agentsAnon i with rfl | rfl
      · exact qA
      · exact qB
  · intro hS
    obtain ⟨-, -, -, -, hall⟩ := hS
    have hexec : X.execOk axes path3InstanceAnon (rfl : lateGPAnon.agents = path3InstanceAnon.team)
        (lateDormantRunAnon X) := by
      refine ⟨?_, fun _ _ _ => rfl, fun _ => ?_, fun hb => ?_⟩
      · rw [hcomm, hfaults]
        exact lateDormantRunAnon_noFaults X
      · rename_i hsim
        rw [hstart] at hsim
        exact absurd hsim (by decide)
      · rw [hgoal] at hb
        exact absurd hb (by decide)
    have hr := hall rfl (lateDormantRunAnon X) (lateDormantRunAnon_wakeRun X) rfl hexec
    unfold Parts.read at hr
    rw [hgoal, hterm] at hr
    obtain ⟨T, v, hT⟩ := (hr : ∃ T v, ∀ a ∈ goodTeamOf (p := lateGPAnon) (w := path3InstanceAnon),
      agentPosition (lateDormantRunAnon X) T a = v ∧ True)
    have hA : lateAAnon ∈ goodTeamOf (p := lateGPAnon) (w := path3InstanceAnon) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, by decide⟩
    have hB : lateBAnon ∈ goodTeamOf (p := lateGPAnon) (w := path3InstanceAnon) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, by decide⟩
    have h01 : lateV0Anon = lateV1Anon :=
      (lateDormantRunAnon_posA X T).symm.trans
        (((hT _ hA).1).trans (((hT _ hB).1).symm.trans (lateDormantRunAnon_posB X T)))
    exact absurd (congrArg Fin.val h01) (by decide)

/-- **The anonymous item of (d) is false as stated** (same defect as #3275 and #3276): the generated
`axes_anonymous` sets no `labelSpace`, so it is the default `.team`, whose admission asks
`labelBound ≤ 0`, while `path3Instance` has `labelBound = 1` (labels `1, 2`). So `model_anonymous`
admits no algorithm on `path3Instance`. -/
theorem late_anonymous_not_admits_path3 (u : model_anonymous.Algo) :
    ¬ model_anonymous.admits u path3Instance := by
  rintro ⟨-, hok⟩
  have h : LabelSpaceOk axes_anonymous.labelSpace path3Instance := hok.2.2.2.2.2.2.2.2.2.2.2
  exact Nat.not_succ_le_zero 0 (h : (1 : ℕ) ≤ 0)

/-- **(d), variant `anonymous`**: a program solving the instance in `model_anonymous` does not solve it in the
dormant model. -/
theorem dormant_late_agent_anonymous :
    ∃ u : {u : GraphUniformProgram // parts_anonymous.uniformAdmissible u},
      model_anonymous.admits u path3InstanceAnon ∧ model_anonymous.Solves u path3InstanceAnon ∧
        ¬ (composeTStart axes_anonymous familyGoal false parts_anonymous).Solves u path3InstanceAnon := by
  exact path3Anon_late_agent parts_anonymous axes_anonymous familyGoal
    rfl rfl rfl rfl rfl rfl rfl rfl
    (path3Anon_instanceOk parts_anonymous axes_anonymous rfl trivial rfl rfl rfl rfl rfl) rfl

/-- **(d), variant `homonymous`**: a program solving the instance in `model_homonymous` does not solve it in the
dormant model. -/
theorem dormant_late_agent_homonymous :
    ∃ u : {u : GraphUniformProgram // parts_homonymous.uniformAdmissible u},
      model_homonymous.admits (noAdvice u) path3Instance ∧ model_homonymous.Solves (noAdvice u) path3Instance ∧
        ¬ (composeArbitraryTStart axes_homonymous familyGoal false parts_homonymous).withAdvice.Solves (noAdvice u) path3Instance := by
  obtain ⟨u, -, hs, hns⟩ := path3_late_agent parts_homonymous axes_homonymous familyGoal
    rfl rfl rfl rfl rfl rfl rfl rfl
    (path3_instanceOk parts_homonymous axes_homonymous rfl trivial rfl rfl rfl rfl rfl rfl) rfl
  exact ⟨u, path3_arbitraryInstanceOk parts_homonymous axes_homonymous rfl trivial rfl rfl rfl rfl
    rfl rfl, hs, hns⟩

/-- **(d), variant `labelled`**: a program solving the instance in `model_labelled` does not solve it in the
dormant model. -/
theorem dormant_late_agent_labelled :
    ∃ u : {u : GraphUniformProgram // parts_labelled.uniformAdmissible u},
      model_labelled.admits u path3Instance ∧ model_labelled.Solves u path3Instance ∧
        ¬ (composeTStart axes_labelled familyGoal false parts_labelled).Solves u path3Instance := by
  exact path3_late_agent parts_labelled axes_labelled familyGoal
    rfl rfl rfl rfl rfl rfl rfl rfl
    (path3_instanceOk parts_labelled axes_labelled rfl
      (fun i j h => Fin.ext (Nat.succ_injective h)) rfl rfl rfl rfl rfl rfl) rfl

end

end MobilityMatters.Assemble.GraphAgents.Compose
