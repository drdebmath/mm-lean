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
# (c) Non-triviality of the dormant reading on the path `0-1-2` (hub task #1643, subtask)

Contract #1643 (c), approved by the coordinator ruling of 9 Dec 2026: the idle program
(`idleUniform`, every agent stays) is admitted on `path3Instance` and does not gather it in the
dormant reading. Witness run: the fully synchronous run (a wake run, `wakeRun_of_FSync`), where the
agents stay at nodes 0 and 1. One generic lemma over `Parts`, instantiated by name for the three
gathering-graphs variants (ruling Q3).

The dormant twins of the generated models (generator patch of #1643): `model_anonymous_dormant` and
`model_labelled_dormant` are `composeTStart axes_X familyGoal false parts_X`; `model_homonymous`
is `withAdvice (composeArbitraryT …)`, so `model_homonymous_dormant` is
`withAdvice (composeArbitraryTStart axes_homonymous familyGoal false parts_homonymous)`. The witness
instance `path3Instance` (labels `1, 2`) is admitted by all three (`path3_instanceOk`,
`path3_arbitraryInstanceOk` in `DormantStart.lean`).

Sources: [Dieudonne2016Anonymous] p.2, [Devismes2026Homonymous] p.2-3, [Bouchard2023Chatter] p.2
(adversarial wake-up with wake-on-visit; the fully synchronous run is one of the adversary's choices).
Witness run `path3IdleRun`: the engine's step iterated from `Parts.initialConf`, `sched = univ`,
whiteboards `0`; it is fault-free (`path3IdleRun_noFaults`), fully synchronous, hence a wake run
(`wakeRun_of_FSync`), and its agents never move (`path3IdleRun_pos`), so A stays at node `0` and B at
node `1`.

| contract item | Lean name | status |
|---|---|---|
| (c) generic over `Parts` | `path3_idle_not_dormant_gathers` | PROVED |
| (c) `homonymous` | `dormant_idle_not_gathers_homonymous` | PROVED |
| (c) `labelled` | `dormant_idle_not_gathers_labelled` | PROVED |
| (c) `anonymous` | `dormant_idle_not_gathers_anonymous` (over `path3InstanceAnon`) | PROVED (restubbed 9 Dec 2026; the statement over `path3Instance` was false, refuted by `dormant_anonymous_not_admits_path3`, kept as documentation; proof via the helper copy `path3Anon_idle_not_dormant_gathers` of the generic lemma over the twin witness) |
-/

namespace MobilityMatters.Assemble.GraphAgents.Compose

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.GatheringGraphs.Models

noncomputable section

/-- The idle program run by the team of `path3Instance`. -/
abbrev path3IP : GraphAgentProgram := idleUniform.runProgram path3Instance.team

/-- The runs of the idle program on `path3Instance`. -/
abbrev Path3IE : Type :=
  Common.RelaxedExecution (graphAgentSystem path3Instance path3IP) (path3IP.toAlgorithm path3Instance)

/-- One fully synchronous round of the idle program with empty whiteboards. -/
def path3IdleStep :
    Common.Configuration (graphAgentSystem path3Instance path3IP) path3IP.stateType →
      Common.Configuration (graphAgentSystem path3Instance path3IP) path3IP.stateType :=
  Common.step (graphAgentSystem path3Instance path3IP) (path3IP.toAlgorithm path3Instance)
    Set.univ ⟨fun _ => 0, ()⟩

/-- **The witness run** of (c): fully synchronous (`sched = univ`), whiteboards `0`, from the
initial configuration of the parts, every round the engine's step. -/
def path3IdleRun (X : Parts) : Path3IE where
  conf t := path3IdleStep^[t] (X.initialConf path3Instance path3IP rfl)
  sched _ := Set.univ
  adv _ := ⟨fun _ => 0, ()⟩

/-- Every agent of the witness run follows the engine step at every round: configuration `t + 1` is
`path3IdleStep` applied to configuration `t`, by `Function.iterate_succ_apply'`. Used for
`path3IdleRun_noFaults` and `path3IdleRun_pos`. -/
theorem path3IdleRun_follows (X : Parts) (t : ℕ) (i : Fin path3IP.agents) :
    (path3IdleRun X).FollowsStep t i := by
  unfold Common.RelaxedExecution.FollowsStep
  show (path3IdleStep^[t + 1] (X.initialConf path3Instance path3IP rfl)) i =
    path3IdleStep (path3IdleStep^[t] (X.initialConf path3Instance path3IP rfl)) i
  rw [Function.iterate_succ_apply']

/-- The witness run is fault-free, since every agent follows the step each round
(`path3IdleRun_follows`). Used in `path3_idle_not_dormant_gathers` to build the execution
hypothesis `execOk` under the models without faults. -/
theorem path3IdleRun_noFaults (X : Parts) : Common.NoFaults (path3IdleRun X) :=
  fun t i => path3IdleRun_follows X t i

/-- **The agents of the witness run never move.** -/
theorem path3IdleRun_pos (X : Parts) (t : ℕ) (i : Fin path3IP.agents) :
    agentPosition (path3IdleRun X) t i = agentPosition (path3IdleRun X) 0 i := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [← ih]
    unfold agentPosition
    rw [path3IdleRun_follows X t i]
    exact (Common.step_active_position _ _ _ _ _ (Set.mem_univ i)).trans rfl

/-- The witness run is fully synchronous: its schedule is `Set.univ` at every round. Used in
`path3_idle_not_dormant_gathers` with `wakeRun_of_FSync` to show it is a wake run. -/
theorem path3IdleRun_fsync (X : Parts) : MobilityMatters.Schedule.IsFSync (path3IdleRun X).sched := fun _ => rfl


/-- **(c) generic**: the idle program does not gather on the path `0-1-2` over wake runs. -/
theorem path3_idle_not_dormant_gathers (X : Parts) (axes : GraphAgentAxes) (goal : GraphAgentGoal)
    (hcomm : X.communication = Assumptions.Model.Communication.None.meaning)
    (hfaults : X.faults = Assumptions.Model.Faults.None.meaning)
    (hnm : X.nodeMemory = Assumptions.Model.NodeMemory.None.meaning)
    (hgoal : X.goal = Assumptions.Family.GatheringGraphs.Goal.meaning)
    (hterm : X.termination = Assumptions.Family.Termination.Return.meaning)
    (hknow : X.knowledge = Assumptions.Family.Knowledge.None.meaning)
    (htop : X.topology = Assumptions.Model.Topology.Arbitrary.meaning)
    (hstart : X.start = Assumptions.Family.Start.Delay.meaning)
    (hok : X.instanceOk axes path3Instance) :
    (composeUW axes goal X).admits (idleAlgoOf X) path3Instance ∧
      ¬ (composeUW axes goal X).Solves (idleAlgoOf X) path3Instance := by
  refine ⟨⟨rfl, hok⟩, ?_⟩
  intro hS
  obtain ⟨-, -, -, -, hall⟩ := hS
  have hg : 1 ≤ path3Instance.goodCount := by decide
  have hexec : X.execOk axes path3Instance (rfl : path3IP.agents = path3Instance.team)
      (path3IdleRun X) := by
    refine ⟨?_, fun _ _ _ => rfl, fun _ => rfl, fun hb => ?_⟩
    · rw [hcomm, hfaults]
      exact path3IdleRun_noFaults X
    · rw [hgoal] at hb
      exact absurd hb (by decide)
  have hr := hall rfl (path3IdleRun X) (wakeRun_of_FSync (path3IdleRun X) (path3IdleRun_fsync X) hg).1
    rfl hexec
  unfold Parts.read at hr
  rw [hgoal, hterm] at hr
  obtain ⟨T, v, hT⟩ := (hr : ∃ T v, ∀ a ∈ goodTeamOf (p := path3IP) (w := path3Instance),
    agentPosition (path3IdleRun X) T a = v ∧ True)
  have hA : (⟨0, by decide⟩ : Fin path3IP.agents) ∈ goodTeamOf (p := path3IP) (w := path3Instance) :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, by decide⟩
  have hB : (⟨1, by decide⟩ : Fin path3IP.agents) ∈ goodTeamOf (p := path3IP) (w := path3Instance) :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, by decide⟩
  have h01 := ((hT _ hA).1).trans ((hT _ hB).1).symm
  have h0 : agentPosition (path3IdleRun X) 0 ⟨0, by decide⟩ =
      agentPosition (path3IdleRun X) 0 ⟨1, by decide⟩ :=
    (path3IdleRun_pos X T ⟨0, by decide⟩).symm.trans (h01.trans (path3IdleRun_pos X T ⟨1, by decide⟩))
  exact absurd (congrArg Fin.val h0) (show ¬ ((0 : ℕ) = 1) by decide)

/-- **The stub of `dormant_idle_not_gathers_anonymous` is false** (posted on #3276): the variant
`anonymous` keeps the default label space `.team` (`axes_anonymous` sets no `labelSpace`), whose
admission asks `labelBound ≤ 0`, while `path3Instance` has `labelBound = 1` (labels `1, 2`). So the
dormant anonymous model does not admit `path3Instance`, for any program. -/
theorem dormant_anonymous_not_admits_path3
    (u : (composeTStart axes_anonymous familyGoal false parts_anonymous).Algo) :
    ¬ (composeTStart axes_anonymous familyGoal false parts_anonymous).admits u path3Instance := by
  rintro ⟨-, hok⟩
  have h : LabelSpaceOk axes_anonymous.labelSpace path3Instance := hok.2.2.2.2.2.2.2.2.2.2.2
  exact Nat.not_succ_le_zero 0 (h : (1 : ℕ) ≤ 0)

/-- Helper (restub of 9 Dec 2026): the idle program run by the team of the twin witness
`path3InstanceAnon`; the definitions and lemmas below copy those over `path3Instance`. -/
abbrev path3AnonIP : GraphAgentProgram := idleUniform.runProgram path3InstanceAnon.team

/-- The runs of the idle program on `path3InstanceAnon`. -/
abbrev Path3AnonIE : Type :=
  Common.RelaxedExecution (graphAgentSystem path3InstanceAnon path3AnonIP) (path3AnonIP.toAlgorithm path3InstanceAnon)

/-- One fully synchronous round of the idle program with empty whiteboards. -/
def path3AnonIdleStep :
    Common.Configuration (graphAgentSystem path3InstanceAnon path3AnonIP) path3AnonIP.stateType →
      Common.Configuration (graphAgentSystem path3InstanceAnon path3AnonIP) path3AnonIP.stateType :=
  Common.step (graphAgentSystem path3InstanceAnon path3AnonIP) (path3AnonIP.toAlgorithm path3InstanceAnon)
    Set.univ ⟨fun _ => 0, ()⟩

/-- **The witness run** of (c): fully synchronous (`sched = univ`), whiteboards `0`, from the
initial configuration of the parts, every round the engine's step. -/
def path3AnonIdleRun (X : Parts) : Path3AnonIE where
  conf t := path3AnonIdleStep^[t] (X.initialConf path3InstanceAnon path3AnonIP rfl)
  sched _ := Set.univ
  adv _ := ⟨fun _ => 0, ()⟩

/-- Every agent of the twin witness run follows the engine step at every round: configuration `t + 1`
is `path3AnonIdleStep` applied to configuration `t`. Copy of `path3IdleRun_follows` over
`path3InstanceAnon`; used for `path3AnonIdleRun_noFaults` and `path3AnonIdleRun_pos`. -/
theorem path3AnonIdleRun_follows (X : Parts) (t : ℕ) (i : Fin path3AnonIP.agents) :
    (path3AnonIdleRun X).FollowsStep t i := by
  unfold Common.RelaxedExecution.FollowsStep
  show (path3AnonIdleStep^[t + 1] (X.initialConf path3InstanceAnon path3AnonIP rfl)) i =
    path3AnonIdleStep (path3AnonIdleStep^[t] (X.initialConf path3InstanceAnon path3AnonIP rfl)) i
  rw [Function.iterate_succ_apply']

/-- The twin witness run is fault-free, by `path3AnonIdleRun_follows`. Used in
`path3Anon_idle_not_dormant_gathers` to build `execOk`. -/
theorem path3AnonIdleRun_noFaults (X : Parts) : Common.NoFaults (path3AnonIdleRun X) :=
  fun t i => path3AnonIdleRun_follows X t i

/-- **The agents of the witness run never move.** -/
theorem path3AnonIdleRun_pos (X : Parts) (t : ℕ) (i : Fin path3AnonIP.agents) :
    agentPosition (path3AnonIdleRun X) t i = agentPosition (path3AnonIdleRun X) 0 i := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [← ih]
    unfold agentPosition
    rw [path3AnonIdleRun_follows X t i]
    exact (Common.step_active_position _ _ _ _ _ (Set.mem_univ i)).trans rfl

/-- The twin witness run is fully synchronous: its schedule is `Set.univ` at every round. Used in
`path3Anon_idle_not_dormant_gathers` with `wakeRun_of_FSync` to show it is a wake run. -/
theorem path3AnonIdleRun_fsync (X : Parts) : MobilityMatters.Schedule.IsFSync (path3AnonIdleRun X).sched := fun _ => rfl


/-- **(c) generic**: the idle program does not gather on the path `0-1-2` over wake runs. -/
theorem path3Anon_idle_not_dormant_gathers (X : Parts) (axes : GraphAgentAxes) (goal : GraphAgentGoal)
    (hcomm : X.communication = Assumptions.Model.Communication.None.meaning)
    (hfaults : X.faults = Assumptions.Model.Faults.None.meaning)
    (_hnm : X.nodeMemory = Assumptions.Model.NodeMemory.None.meaning)
    (hgoal : X.goal = Assumptions.Family.GatheringGraphs.Goal.meaning)
    (hterm : X.termination = Assumptions.Family.Termination.Return.meaning)
    (_hknow : X.knowledge = Assumptions.Family.Knowledge.None.meaning)
    (_htop : X.topology = Assumptions.Model.Topology.Arbitrary.meaning)
    (_hstart : X.start = Assumptions.Family.Start.Delay.meaning)
    (hok : X.instanceOk axes path3InstanceAnon) :
    (composeUW axes goal X).admits (idleAlgoOf X) path3InstanceAnon ∧
      ¬ (composeUW axes goal X).Solves (idleAlgoOf X) path3InstanceAnon := by
  refine ⟨⟨rfl, hok⟩, ?_⟩
  intro hS
  obtain ⟨-, -, -, -, hall⟩ := hS
  have hg : 1 ≤ path3InstanceAnon.goodCount := by decide
  have hexec : X.execOk axes path3InstanceAnon (rfl : path3AnonIP.agents = path3InstanceAnon.team)
      (path3AnonIdleRun X) := by
    refine ⟨?_, fun _ _ _ => rfl, fun _ => rfl, fun hb => ?_⟩
    · rw [hcomm, hfaults]
      exact path3AnonIdleRun_noFaults X
    · rw [hgoal] at hb
      exact absurd hb (by decide)
  have hr := hall rfl (path3AnonIdleRun X) (wakeRun_of_FSync (path3AnonIdleRun X) (path3AnonIdleRun_fsync X) hg).1
    rfl hexec
  unfold Parts.read at hr
  rw [hgoal, hterm] at hr
  obtain ⟨T, v, hT⟩ := (hr : ∃ T v, ∀ a ∈ goodTeamOf (p := path3AnonIP) (w := path3InstanceAnon),
    agentPosition (path3AnonIdleRun X) T a = v ∧ True)
  have hA : (⟨0, by decide⟩ : Fin path3AnonIP.agents) ∈ goodTeamOf (p := path3AnonIP) (w := path3InstanceAnon) :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, by decide⟩
  have hB : (⟨1, by decide⟩ : Fin path3AnonIP.agents) ∈ goodTeamOf (p := path3AnonIP) (w := path3InstanceAnon) :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, by decide⟩
  have h01 := ((hT _ hA).1).trans ((hT _ hB).1).symm
  have h0 : agentPosition (path3AnonIdleRun X) 0 ⟨0, by decide⟩ =
      agentPosition (path3AnonIdleRun X) 0 ⟨1, by decide⟩ :=
    (path3AnonIdleRun_pos X T ⟨0, by decide⟩).symm.trans (h01.trans (path3AnonIdleRun_pos X T ⟨1, by decide⟩))
  exact absurd (congrArg Fin.val h0) (show ¬ ((0 : ℕ) = 1) by decide)

/-- **(c), variant `anonymous`**: the idle program does not gather in the dormant model, on the twin
witness `path3InstanceAnon` (labels `0, 1`, label space `.team`). -/
theorem dormant_idle_not_gathers_anonymous :
    (composeTStart axes_anonymous familyGoal false parts_anonymous).admits (idleAlgoOf parts_anonymous) path3InstanceAnon ∧
      ¬ (composeTStart axes_anonymous familyGoal false parts_anonymous).Solves (idleAlgoOf parts_anonymous) path3InstanceAnon := by
  obtain ⟨-, hns⟩ := path3Anon_idle_not_dormant_gathers parts_anonymous axes_anonymous familyGoal
    rfl rfl rfl rfl rfl rfl rfl rfl
    (path3Anon_instanceOk parts_anonymous axes_anonymous rfl trivial rfl rfl rfl rfl rfl)
  exact ⟨⟨rfl, path3Anon_instanceOk parts_anonymous axes_anonymous rfl trivial rfl rfl rfl rfl rfl⟩, hns⟩

/-- **(c), variant `homonymous`**: the idle program does not gather in the dormant model. -/
theorem dormant_idle_not_gathers_homonymous :
    (composeArbitraryTStart axes_homonymous familyGoal false parts_homonymous).withAdvice.admits (noAdvice (idleAlgoOf parts_homonymous)) path3Instance ∧
      ¬ (composeArbitraryTStart axes_homonymous familyGoal false parts_homonymous).withAdvice.Solves (noAdvice (idleAlgoOf parts_homonymous)) path3Instance := by
  obtain ⟨-, hns⟩ := path3_idle_not_dormant_gathers parts_homonymous axes_homonymous familyGoal
    rfl rfl rfl rfl rfl rfl rfl rfl
    (path3_instanceOk parts_homonymous axes_homonymous rfl trivial rfl rfl rfl rfl rfl rfl)
  exact ⟨path3_arbitraryInstanceOk parts_homonymous axes_homonymous rfl trivial rfl rfl rfl rfl rfl rfl,
    hns⟩

/-- **(c), variant `labelled`**: the idle program does not gather in the dormant model. -/
theorem dormant_idle_not_gathers_labelled :
    (composeTStart axes_labelled familyGoal false parts_labelled).admits (idleAlgoOf parts_labelled) path3Instance ∧
      ¬ (composeTStart axes_labelled familyGoal false parts_labelled).Solves (idleAlgoOf parts_labelled) path3Instance := by
  exact path3_idle_not_dormant_gathers parts_labelled axes_labelled familyGoal
    rfl rfl rfl rfl rfl rfl rfl rfl
    (path3_instanceOk parts_labelled axes_labelled rfl
      (fun i j h => Fin.ext (Nat.succ_injective h)) rfl rfl rfl rfl rfl rfl)

end

end MobilityMatters.Assemble.GraphAgents.Compose
