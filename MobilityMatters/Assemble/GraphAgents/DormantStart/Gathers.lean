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
# (b) Satisfiability of the dormant reading on the path `0-1-2` (hub task #1643, subtask)

Contract #1643 (b), approved by the coordinator ruling of 9 Dec 2026. Over every wake run of #107
(`WakeRun`: the adversary wakes some agent at a round of its choice, every visited agent is woken in
the round of the visit), some silent uniform program gathers the two agents of `path3Instance`
(A at node `0`, B at node `1`). Intended program (3 states, ignores labels): fresh at degree 1 ->
leave by port 0, go to `osc`; fresh at degree 2 -> leave by port 0, go to `stay`; `osc` -> leave by
port 0; `stay` -> stay. If A wakes first, A reaches node 1 in the next round, where B is (B is woken
there, `WokenByVisit`); if B wakes first, B reaches node 0, where A is; if both wake in the same
round they swap, B stays at 0 and A is back at 0 one round later. The ruling asks the proof to cover
the A-first case explicitly via `WokenByVisit` and the same-round swap.
Sources: [Dieudonne2016Anonymous] p.2, [Devismes2026Homonymous] p.2-3, [Bouchard2023Chatter] p.2
(adversarial wake-up, wake-on-visit). One generic lemma over `Parts`, instantiated by name for the three gathering-graphs variants
(ruling Q3).

The dormant twins of the generated models (generator patch of #1643): `model_anonymous_dormant` and
`model_labelled_dormant` are `composeTStart axes_X familyGoal false parts_X`; `model_homonymous`
is `withAdvice (composeArbitraryT …)`, so `model_homonymous_dormant` is
`withAdvice (composeArbitraryTStart axes_homonymous familyGoal false parts_homonymous)`. The witness
instance `path3Instance` (labels `1, 2`) is admitted by all three (`path3_instanceOk`,
`path3_arbitraryInstanceOk` in `DormantStart.lean`) except by `model_anonymous_dormant`, whose label
space is `.team`; its item is stated over `path3InstanceAnon`. Restubbed 9 Dec 2026 (coordinator ruling on #1643): the anonymous item is stated over the twin witness `path3InstanceAnon` (labels `0, 1`, `labelBound = 0`, admitted under the label space `.team` by `path3Anon_instanceOk` in `DormantStart.lean`); the refutation over `path3Instance` stays as documentation.
-/

namespace MobilityMatters.Assemble.GraphAgents.Compose

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.GatheringGraphs.Models

noncomputable section

def path3Next (s : Fin 3) (deg : ℕ) : Fin 3 :=
  if s = 0 then (if deg = 1 then 1 else 2) else s

def path3Act (D : ℕ) (s : Fin 3) : MobilityMatters.Graphs.AgentsRound.AgentAct (Fin D) :=
  if s = 2 then .stay else if h : 0 < D then .leave ⟨0, h⟩ else .stay

def path3GatherUniform : GraphUniformProgram where
  states := 3
  hstates := by decide
  dataStates := 1
  hdata := le_rfl
  init := 0
  initLight := fun _ => ⟨⟨none, 0⟩, none, ()⟩
  compute := fun D s v => (path3Next s v.degree, v.own, path3Act D s)
  output := fun _ => ⟨fun _ _ => ⟨none, none, none, none⟩⟩

theorem path3GatherUniform_silent : path3GatherUniform.Silent := fun _ _ _ => rfl

abbrev path3GP : GraphAgentProgram := path3GatherUniform.runProgram path3Instance.team

abbrev Path3GE : Type :=
  Common.RelaxedExecution (graphAgentSystem path3Instance path3GP) (path3GP.toAlgorithm path3Instance)

def path3St (e : Path3GE) (t : ℕ) (i : Fin path3GP.agents) : Fin 3 := (e.conf t i).2

theorem path3_step_state (e : Path3GE) {t : ℕ} {i : Fin path3GP.agents}
    (hf : e.FollowsStep t i) (hi : i ∈ e.sched t) :
    path3St e (t + 1) i = path3Next (path3St e t i) (path3PortGraph.degree (agentPosition e t i)) := by
  unfold path3St
  rw [hf, Common.step_active _ _ _ _ _ hi]
  rfl

theorem path3_step_stay (e : Path3GE) {t : ℕ} {i : Fin path3GP.agents}
    (hf : e.FollowsStep t i) (hi : i ∈ e.sched t) (hs : path3St e t i = 2) :
    agentPosition e (t + 1) i = agentPosition e t i := by
  unfold agentPosition
  unfold path3St at hs
  rw [hf]
  simp only [Common.step, ite_eq_left hi]
  show (graphAgentSystem path3Instance path3GP).move _ _ i (path3Act 2 (e.conf t i).2) = _
  unfold path3Act
  rw [ite_eq_left hs]
  rfl

theorem path3_step_move (e : Path3GE) {t : ℕ} {i : Fin path3GP.agents}
    (hf : e.FollowsStep t i) (hi : i ∈ e.sched t) (hs : path3St e t i ≠ 2) :
    agentPosition e (t + 1) i = path3PortGraph.nbr (agentPosition e t i) 0 := by
  unfold agentPosition
  unfold path3St at hs
  rw [hf]
  simp only [Common.step, ite_eq_left hi]
  show (graphAgentSystem path3Instance path3GP).move _ _ i (path3Act 2 (e.conf t i).2) = _
  unfold path3Act
  rw [ite_eq_right hs, dite_eq_left (by decide : 0 < 2)]
  exact if_pos ((by decide : ∀ v : Fin 3, 0 < path3PortGraph.degree v) _)

theorem path3_step_inactive (e : Path3GE) {t : ℕ} {i : Fin path3GP.agents}
    (hf : e.FollowsStep t i) (hi : i ∉ e.sched t) :
    agentPosition e (t + 1) i = agentPosition e t i := by
  unfold agentPosition
  rw [Common.RelaxedExecution.inactive_unchanged hf hi]

def p3v0 : Fin path3Instance.n := ⟨0, by decide⟩
def p3v1 : Fin path3Instance.n := ⟨1, by decide⟩

theorem p3_nbr0 : path3PortGraph.nbr p3v0 0 = p3v1 := rfl
theorem p3_nbr1 : path3PortGraph.nbr p3v1 0 = p3v0 := rfl
theorem p3_deg0 : path3PortGraph.degree p3v0 = 1 := by decide
theorem p3_deg1 : path3PortGraph.degree p3v1 = 2 := by decide

def path3A : Fin path3GP.agents := ⟨0, by decide⟩
def path3B : Fin path3GP.agents := ⟨1, by decide⟩

theorem path3_agents (i : Fin path3GP.agents) : i = path3A ∨ i = path3B := by
  have hi : i.val < 2 := i.isLt
  by_cases h : i.val = 0
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Fin.ext (show i.val = 1 by omega))

theorem path3_frozen (e : Path3GE) (hnf : Common.NoFaults e) {T : ℕ}
    (hT : ∀ t < T, ∀ i, i ∉ e.sched t) : ∀ t ≤ T, ∀ i, e.conf t i = e.conf 0 i := by
  intro t
  induction t with
  | zero => intro _ _; rfl
  | succ t ih =>
    intro ht i
    rw [Common.RelaxedExecution.inactive_unchanged (hnf t i) (hT t (by omega) i)]
    exact ih (by omega) i

theorem path3_A_first (e : Path3GE) (hnf : Common.NoFaults e) (hv : WokenByVisit e) {T : ℕ}
    (pA : agentPosition e T path3A = p3v0) (pB : agentPosition e T path3B = p3v1)
    (sA : path3St e T path3A = 0) (hA : path3A ∈ e.sched T) (hB : path3B ∉ e.sched T) :
    agentPosition e (T + 1) path3A = agentPosition e (T + 1) path3B ∧ path3B ∈ e.sched (T + 1) := by
  have hpos : agentPosition e (T + 1) path3A = agentPosition e (T + 1) path3B := by
    rw [path3_step_move e (hnf T _) hA (by rw [sA]; decide), pA,
      path3_step_inactive e (hnf T _) hB, pB, p3_nbr0]
  exact ⟨hpos, hv (T + 1) path3B path3A (by decide) hpos⟩

theorem path3_B_first (e : Path3GE) (hnf : Common.NoFaults e) {T : ℕ}
    (pA : agentPosition e T path3A = p3v0) (pB : agentPosition e T path3B = p3v1)
    (sB : path3St e T path3B = 0) (hA : path3A ∉ e.sched T) (hB : path3B ∈ e.sched T) :
    agentPosition e (T + 1) path3A = agentPosition e (T + 1) path3B := by
  rw [path3_step_move e (hnf T _) hB (by rw [sB]; decide), pB,
    path3_step_inactive e (hnf T _) hA, pA, p3_nbr1]

theorem path3_swap (e : Path3GE) (hnf : Common.NoFaults e) (hw : IsWakeSchedule e.sched) {T : ℕ}
    (pA : agentPosition e T path3A = p3v0) (pB : agentPosition e T path3B = p3v1)
    (sA : path3St e T path3A = 0) (sB : path3St e T path3B = 0)
    (hA : path3A ∈ e.sched T) (hB : path3B ∈ e.sched T) :
    agentPosition e (T + 1) path3A = p3v1 ∧ agentPosition e (T + 1) path3B = p3v0 ∧
      agentPosition e (T + 1 + 1) path3A = agentPosition e (T + 1 + 1) path3B := by
  have a1 : agentPosition e (T + 1) path3A = p3v1 := by
    rw [path3_step_move e (hnf T _) hA (by rw [sA]; decide), pA, p3_nbr0]
  have b1 : agentPosition e (T + 1) path3B = p3v0 := by
    rw [path3_step_move e (hnf T _) hB (by rw [sB]; decide), pB, p3_nbr1]
  have sa1 : path3St e (T + 1) path3A = 1 := by
    rw [path3_step_state e (hnf T _) hA, sA, pA, p3_deg0]; rfl
  have sb1 : path3St e (T + 1) path3B = 2 := by
    rw [path3_step_state e (hnf T _) hB, sB, pB, p3_deg1]; rfl
  refine ⟨a1, b1, ?_⟩
  rw [path3_step_move e (hnf (T + 1) _) (hw T _ hA) (by rw [sa1]; decide), a1,
    path3_step_stay e (hnf (T + 1) _) (hw T _ hB) sb1, b1, p3_nbr1]

theorem path3_gathers_run (X : Parts) (e : Path3GE) (hnf : Common.NoFaults e) (hw : WakeRun e)
    (h : path3GP.agents = path3Instance.team)
    (h0 : e.conf 0 = X.initialConf path3Instance path3GP h) :
    ∃ T, agentPosition e T path3A = agentPosition e T path3B := by
  classical
  have hex : ∃ t, path3A ∈ e.sched t ∨ path3B ∈ e.sched t := by
    obtain ⟨t, i, -, hi⟩ := hw.2.2
    rcases path3_agents i with rfl | rfl
    exacts [⟨t, Or.inl hi⟩, ⟨t, Or.inr hi⟩]
  have hmin : ∀ t < Nat.find hex, ∀ i, i ∉ e.sched t := by
    intro t ht i hi
    have := Nat.find_min hex ht
    rcases path3_agents i with rfl | rfl
    exacts [this (Or.inl hi), this (Or.inr hi)]
  have hfr := path3_frozen e hnf hmin (Nat.find hex) le_rfl
  have pA : agentPosition e (Nat.find hex) path3A = p3v0 := by
    unfold agentPosition; rw [hfr, h0]; rfl
  have pB : agentPosition e (Nat.find hex) path3B = p3v1 := by
    unfold agentPosition; rw [hfr, h0]; rfl
  have sA : path3St e (Nat.find hex) path3A = 0 := by
    unfold path3St; rw [hfr, h0]; rfl
  have sB : path3St e (Nat.find hex) path3B = 0 := by
    unfold path3St; rw [hfr, h0]; rfl
  by_cases hA : path3A ∈ e.sched (Nat.find hex) <;> by_cases hB : path3B ∈ e.sched (Nat.find hex)
  · exact ⟨_, (path3_swap e hnf hw.1 pA pB sA sB hA hB).2.2⟩
  · exact ⟨_, (path3_A_first e hnf hw.2.1 pA pB sA hA hB).1⟩
  · exact ⟨_, path3_B_first e hnf pA pB sB hA hB⟩
  · exact absurd (Nat.find_spec hex) (by tauto)

/-- **The stub item `dormant_gathers_anonymous` is false** (posted on #3275 and #1643): the generated
`axes_anonymous` sets no `labelSpace`, so it is the default `.team`, and `Parts.instanceOk` asks
`LabelSpaceOk .team w`, i.e. `w.labelBound ≤ 0`; `path3Instance` has `labelBound = 1` (and labels
`1, 2`, which also break `labels i < team + labelBound` at `labelBound = 0`). So no algorithm of the
anonymous dormant model is admitted on `path3Instance`. A witness instance with labels `0, 1` and
`labelBound = 0` would be admitted there (the program below ignores labels). -/
theorem dormant_anonymous_not_admits :
    ¬ ∃ u : (composeTStart axes_anonymous familyGoal false parts_anonymous).Algo,
      (composeTStart axes_anonymous familyGoal false parts_anonymous).admits u path3Instance := by
  rintro ⟨u, -, hok⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hls⟩ := hok
  have : path3Instance.labelBound ≤ 0 := hls
  exact absurd this (by decide)

/-- **(b) generic**: on the path `0-1-2`, some program gathers over every wake run. -/
theorem path3_dormant_gathers (X : Parts) (axes : GraphAgentAxes) (goal : GraphAgentGoal)
    (hcomm : X.communication = Assumptions.Model.Communication.None.meaning)
    (hfaults : X.faults = Assumptions.Model.Faults.None.meaning)
    (hnm : X.nodeMemory = Assumptions.Model.NodeMemory.None.meaning)
    (hgoal : X.goal = Assumptions.Family.GatheringGraphs.Goal.meaning)
    (hterm : X.termination = Assumptions.Family.Termination.Return.meaning)
    (hknow : X.knowledge = Assumptions.Family.Knowledge.None.meaning)
    (htop : X.topology = Assumptions.Model.Topology.Arbitrary.meaning)
    (hstart : X.start = Assumptions.Family.Start.Delay.meaning)
    (hok : X.instanceOk axes path3Instance) :
    ∃ u : {u : GraphUniformProgram // X.uniformAdmissible u},
      (composeUW axes goal X).admits u path3Instance ∧
        (composeUW axes goal X).Solves u path3Instance := by
  refine ⟨⟨path3GatherUniform, fun _ => path3GatherUniform_silent⟩, ⟨rfl, hok⟩, ?_⟩
  show X.graphTaskW axes (path3GatherUniform.runAlgorithm path3Instance.team) path3Instance _
  refine ⟨rfl, ⟨fun hc => runProgram_silent path3GatherUniform
      (fun _ => path3GatherUniform_silent) _ hc, ?_⟩, ?_, fun _ => rfl, ?_⟩
  · refine ⟨0, ?_⟩
    rintro _ ⟨r, -, rfl⟩
    exact le_of_eq (GraphAgentProgram.regBits_of_not_usesReg _ rfl r)
  · intro hx
    rw [hgoal] at hx
    exact absurd hx (by decide)
  · intro h e hw h0 hx
    have hnf : Common.NoFaults e := by
      have h1 := hx.1
      rw [hcomm, hfaults] at h1
      exact h1
    obtain ⟨T, hT⟩ := path3_gathers_run X e hnf hw h h0
    unfold Parts.read
    rw [hgoal, hterm]
    show ∃ T v, ∀ a ∈ goodTeamOf (p := path3GP) (w := path3Instance),
      agentPosition e T a = v ∧ True
    refine ⟨T, agentPosition e T path3A, fun i _ => ⟨?_, trivial⟩⟩
    rcases path3_agents i with rfl | rfl
    · rfl
    · exact hT.symm

/-! ## Status (hub task #3275, 9 Dec 2026)

Sources: [Dieudonne2016Anonymous] p.2, [Devismes2026Homonymous] p.2-3, [Bouchard2023Chatter] p.2
(adversarial wake-up, wake-on-visit); the model is #107's `WakeRun`/`composeUW`.

| contract item | Lean name | status |
|---|---|---|
| program (3 states, silent, ignores labels) | `path3GatherUniform`, `path3GatherUniform_silent` | definition; silence PROVED |
| A wakes first (B woken by the visit, `WokenByVisit`) | `path3_A_first`, `p3L_A_first` | PROVED |
| B wakes first | `path3_B_first`, `p3L_B_first` | PROVED |
| same-round swap (A at 1, B at 0, gathered one round later) | `path3_swap`, `p3L_swap` | PROVED |
| (b) generic over `Parts`, every wake run | `path3_dormant_gathers` (`path3Instance`), `path3L_dormant_gathers` (`path3InstanceL lab lb`) | PROVED |
| (b) anonymous, over `path3InstanceAnon` | `dormant_gathers_anonymous` | PROVED |
| (b) homonymous (`withAdvice`, `noAdvice`) | `dormant_gathers_homonymous` | PROVED |
| (b) labelled | `dormant_gathers_labelled` | PROVED |
| refutation of the old anonymous item over `path3Instance` | `dormant_anonymous_not_admits` | PROVED (documentation) |

The `p3L_*` lemmas repeat the dynamics for the twin witnesses `path3InstanceL lab lb`: the
program ignores labels, so the proofs are those of the `path3_*` lemmas. Axioms: `propext`,
`Classical.choice`, `Quot.sound`.
-/

/-! ### The same dynamics on the twin witnesses `path3InstanceL lab lb` (helpers for the anonymous
item; the program ignores labels, so the lemmas above carry over verbatim). -/

abbrev path3LGP (lab : Fin 2 → ℕ) (lb : ℕ) : GraphAgentProgram :=
  path3GatherUniform.runProgram (path3InstanceL lab lb).team

abbrev Path3LGE (lab : Fin 2 → ℕ) (lb : ℕ) : Type :=
  Common.RelaxedExecution (graphAgentSystem (path3InstanceL lab lb) (path3LGP lab lb))
    ((path3LGP lab lb).toAlgorithm (path3InstanceL lab lb))

def p3LSt {lab : Fin 2 → ℕ} {lb : ℕ} (e : Path3LGE lab lb) (t : ℕ)
    (i : Fin (path3LGP lab lb).agents) : Fin 3 := (e.conf t i).2

def p3LPos {lab : Fin 2 → ℕ} {lb : ℕ} (e : Path3LGE lab lb) (t : ℕ)
    (i : Fin (path3LGP lab lb).agents) : Fin 3 := agentPosition e t i

theorem p3L_step_state {lab : Fin 2 → ℕ} {lb : ℕ} (e : Path3LGE lab lb) {t : ℕ}
    {i : Fin (path3LGP lab lb).agents} (hf : e.FollowsStep t i) (hi : i ∈ e.sched t) :
    p3LSt e (t + 1) i = path3Next (p3LSt e t i) (path3PortGraph.degree (p3LPos e t i)) := by
  unfold p3LSt
  rw [hf, Common.step_active _ _ _ _ _ hi]
  rfl

theorem p3L_step_stay {lab : Fin 2 → ℕ} {lb : ℕ} (e : Path3LGE lab lb) {t : ℕ}
    {i : Fin (path3LGP lab lb).agents} (hf : e.FollowsStep t i) (hi : i ∈ e.sched t)
    (hs : p3LSt e t i = 2) : p3LPos e (t + 1) i = p3LPos e t i := by
  unfold p3LPos agentPosition
  unfold p3LSt at hs
  rw [hf]
  simp only [Common.step, ite_eq_left hi]
  show (graphAgentSystem (path3InstanceL lab lb) (path3LGP lab lb)).move _ _ i
    (path3Act 2 (e.conf t i).2) = _
  unfold path3Act
  rw [ite_eq_left hs]
  rfl

theorem p3L_step_move {lab : Fin 2 → ℕ} {lb : ℕ} (e : Path3LGE lab lb) {t : ℕ}
    {i : Fin (path3LGP lab lb).agents} (hf : e.FollowsStep t i) (hi : i ∈ e.sched t)
    (hs : p3LSt e t i ≠ 2) : p3LPos e (t + 1) i = path3PortGraph.nbr (p3LPos e t i) 0 := by
  unfold p3LPos agentPosition
  unfold p3LSt at hs
  rw [hf]
  simp only [Common.step, ite_eq_left hi]
  show (graphAgentSystem (path3InstanceL lab lb) (path3LGP lab lb)).move _ _ i
    (path3Act 2 (e.conf t i).2) = _
  unfold path3Act
  rw [ite_eq_right hs, dite_eq_left (by decide : 0 < 2)]
  exact if_pos ((by decide : ∀ v : Fin 3, 0 < path3PortGraph.degree v) _)

theorem p3L_step_inactive {lab : Fin 2 → ℕ} {lb : ℕ} (e : Path3LGE lab lb) {t : ℕ}
    {i : Fin (path3LGP lab lb).agents} (hf : e.FollowsStep t i) (hi : i ∉ e.sched t) :
    p3LPos e (t + 1) i = p3LPos e t i := by
  unfold p3LPos agentPosition
  rw [Common.RelaxedExecution.inactive_unchanged hf hi]

def p3LA (lab : Fin 2 → ℕ) (lb : ℕ) : Fin (path3LGP lab lb).agents := ⟨0, by show (0 : ℕ) < 2; decide⟩
def p3LB (lab : Fin 2 → ℕ) (lb : ℕ) : Fin (path3LGP lab lb).agents := ⟨1, by show (1 : ℕ) < 2; decide⟩

theorem p3L_agents {lab : Fin 2 → ℕ} {lb : ℕ} (i : Fin (path3LGP lab lb).agents) :
    i = p3LA lab lb ∨ i = p3LB lab lb := by
  have hi : i.val < 2 := i.isLt
  by_cases h : i.val = 0
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Fin.ext (show i.val = 1 by omega))

theorem p3L_frozen {lab : Fin 2 → ℕ} {lb : ℕ} (e : Path3LGE lab lb) (hnf : Common.NoFaults e)
    {T : ℕ} (hT : ∀ t < T, ∀ i, i ∉ e.sched t) : ∀ t ≤ T, ∀ i, e.conf t i = e.conf 0 i := by
  intro t
  induction t with
  | zero => intro _ _; rfl
  | succ t ih =>
    intro ht i
    rw [Common.RelaxedExecution.inactive_unchanged (hnf t i) (hT t (by omega) i)]
    exact ih (by omega) i

/-- The A-first case on a twin witness: A reaches node 1 in the next round, where B is woken by
the visit (`WokenByVisit`). -/
theorem p3L_A_first {lab : Fin 2 → ℕ} {lb : ℕ} (e : Path3LGE lab lb) (hnf : Common.NoFaults e)
    (hv : WokenByVisit e) {T : ℕ}
    (pA : p3LPos e T (p3LA lab lb) = 0) (pB : p3LPos e T (p3LB lab lb) = 1)
    (sA : p3LSt e T (p3LA lab lb) = 0) (hA : p3LA lab lb ∈ e.sched T)
    (hB : p3LB lab lb ∉ e.sched T) :
    p3LPos e (T + 1) (p3LA lab lb) = p3LPos e (T + 1) (p3LB lab lb) ∧
      p3LB lab lb ∈ e.sched (T + 1) := by
  have hpos : p3LPos e (T + 1) (p3LA lab lb) = p3LPos e (T + 1) (p3LB lab lb) := by
    rw [p3L_step_move e (hnf T _) hA (by rw [sA]; decide), pA,
      p3L_step_inactive e (hnf T _) hB, pB]
    rfl
  exact ⟨hpos, hv (T + 1) (p3LB lab lb) (p3LA lab lb)
    (fun h => absurd (congrArg Fin.val h : (1 : ℕ) = 0) Nat.one_ne_zero) hpos⟩

theorem p3L_B_first {lab : Fin 2 → ℕ} {lb : ℕ} (e : Path3LGE lab lb) (hnf : Common.NoFaults e)
    {T : ℕ} (pA : p3LPos e T (p3LA lab lb) = 0) (pB : p3LPos e T (p3LB lab lb) = 1)
    (sB : p3LSt e T (p3LB lab lb) = 0) (hA : p3LA lab lb ∉ e.sched T)
    (hB : p3LB lab lb ∈ e.sched T) :
    p3LPos e (T + 1) (p3LA lab lb) = p3LPos e (T + 1) (p3LB lab lb) := by
  rw [p3L_step_move e (hnf T _) hB (by rw [sB]; decide), pB,
    p3L_step_inactive e (hnf T _) hA, pA]
  rfl

/-- The same-round swap on a twin witness: A at 1 and B at 0 after one round, B stays, A is back
at 0 one round later. -/
theorem p3L_swap {lab : Fin 2 → ℕ} {lb : ℕ} (e : Path3LGE lab lb) (hnf : Common.NoFaults e)
    (hw : IsWakeSchedule e.sched) {T : ℕ}
    (pA : p3LPos e T (p3LA lab lb) = 0) (pB : p3LPos e T (p3LB lab lb) = 1)
    (sA : p3LSt e T (p3LA lab lb) = 0) (sB : p3LSt e T (p3LB lab lb) = 0)
    (hA : p3LA lab lb ∈ e.sched T) (hB : p3LB lab lb ∈ e.sched T) :
    p3LPos e (T + 1) (p3LA lab lb) = 1 ∧ p3LPos e (T + 1) (p3LB lab lb) = 0 ∧
      p3LPos e (T + 1 + 1) (p3LA lab lb) = p3LPos e (T + 1 + 1) (p3LB lab lb) := by
  have a1 : p3LPos e (T + 1) (p3LA lab lb) = 1 := by
    rw [p3L_step_move e (hnf T _) hA (by rw [sA]; decide), pA]; rfl
  have b1 : p3LPos e (T + 1) (p3LB lab lb) = 0 := by
    rw [p3L_step_move e (hnf T _) hB (by rw [sB]; decide), pB]; rfl
  have sa1 : p3LSt e (T + 1) (p3LA lab lb) = 1 := by
    rw [p3L_step_state e (hnf T _) hA, sA, pA]; rfl
  have sb1 : p3LSt e (T + 1) (p3LB lab lb) = 2 := by
    rw [p3L_step_state e (hnf T _) hB, sB, pB]; rfl
  refine ⟨a1, b1, ?_⟩
  rw [p3L_step_move e (hnf (T + 1) _) (hw T _ hA) (by rw [sa1]; decide), a1,
    p3L_step_stay e (hnf (T + 1) _) (hw T _ hB) sb1, b1]
  rfl

theorem p3L_gathers_run (X : Parts) {lab : Fin 2 → ℕ} {lb : ℕ} (e : Path3LGE lab lb)
    (hnf : Common.NoFaults e) (hw : WakeRun e)
    (h : (path3LGP lab lb).agents = (path3InstanceL lab lb).team)
    (h0 : e.conf 0 = X.initialConf (path3InstanceL lab lb) (path3LGP lab lb) h) :
    ∃ T, p3LPos e T (p3LA lab lb) = p3LPos e T (p3LB lab lb) := by
  classical
  have hex : ∃ t, p3LA lab lb ∈ e.sched t ∨ p3LB lab lb ∈ e.sched t := by
    obtain ⟨t, i, -, hi⟩ := hw.2.2
    rcases p3L_agents i with rfl | rfl
    exacts [⟨t, Or.inl hi⟩, ⟨t, Or.inr hi⟩]
  have hmin : ∀ t < Nat.find hex, ∀ i, i ∉ e.sched t := by
    intro t ht i hi
    have := Nat.find_min hex ht
    rcases p3L_agents i with rfl | rfl
    exacts [this (Or.inl hi), this (Or.inr hi)]
  have hfr := p3L_frozen e hnf hmin (Nat.find hex) le_rfl
  have pA : p3LPos e (Nat.find hex) (p3LA lab lb) = 0 := by
    unfold p3LPos agentPosition; rw [hfr, h0]; rfl
  have pB : p3LPos e (Nat.find hex) (p3LB lab lb) = 1 := by
    unfold p3LPos agentPosition; rw [hfr, h0]; rfl
  have sA : p3LSt e (Nat.find hex) (p3LA lab lb) = 0 := by
    unfold p3LSt; rw [hfr, h0]; rfl
  have sB : p3LSt e (Nat.find hex) (p3LB lab lb) = 0 := by
    unfold p3LSt; rw [hfr, h0]; rfl
  by_cases hA : p3LA lab lb ∈ e.sched (Nat.find hex) <;>
    by_cases hB : p3LB lab lb ∈ e.sched (Nat.find hex)
  · exact ⟨_, (p3L_swap e hnf hw.1 pA pB sA sB hA hB).2.2⟩
  · exact ⟨_, (p3L_A_first e hnf hw.2.1 pA pB sA hA hB).1⟩
  · exact ⟨_, p3L_B_first e hnf pA pB sB hA hB⟩
  · exact absurd (Nat.find_spec hex) (by tauto)

/-- **(b) generic on a twin witness**: the generic lemma over `Parts`, for the path `0-1-2` with any
labels `lab` and label bound `lb` (`path3InstanceL lab lb`). -/
theorem path3L_dormant_gathers (X : Parts) (axes : GraphAgentAxes) (goal : GraphAgentGoal)
    (lab : Fin 2 → ℕ) (lb : ℕ)
    (hcomm : X.communication = Assumptions.Model.Communication.None.meaning)
    (hfaults : X.faults = Assumptions.Model.Faults.None.meaning)
    (hgoal : X.goal = Assumptions.Family.GatheringGraphs.Goal.meaning)
    (hterm : X.termination = Assumptions.Family.Termination.Return.meaning)
    (hok : X.instanceOk axes (path3InstanceL lab lb)) :
    ∃ u : {u : GraphUniformProgram // X.uniformAdmissible u},
      (composeUW axes goal X).admits u (path3InstanceL lab lb) ∧
        (composeUW axes goal X).Solves u (path3InstanceL lab lb) := by
  refine ⟨⟨path3GatherUniform, fun _ => path3GatherUniform_silent⟩, ⟨rfl, hok⟩, ?_⟩
  show X.graphTaskW axes (path3GatherUniform.runAlgorithm (path3InstanceL lab lb).team)
    (path3InstanceL lab lb) _
  refine ⟨rfl, ⟨fun hc => runProgram_silent path3GatherUniform
      (fun _ => path3GatherUniform_silent) _ hc, ?_⟩, ?_, fun _ => rfl, ?_⟩
  · refine ⟨0, ?_⟩
    rintro _ ⟨r, -, rfl⟩
    exact le_of_eq (GraphAgentProgram.regBits_of_not_usesReg _ rfl r)
  · intro hx
    rw [hgoal] at hx
    exact absurd hx (by decide)
  · intro h e hw h0 hx
    have hnf : Common.NoFaults e := by
      have h1 := hx.1
      rw [hcomm, hfaults] at h1
      exact h1
    obtain ⟨T, hT⟩ := p3L_gathers_run X e hnf hw h h0
    unfold Parts.read
    rw [hgoal, hterm]
    show ∃ T v, ∀ a ∈ goodTeamOf (p := path3LGP lab lb) (w := path3InstanceL lab lb),
      agentPosition e T a = v ∧ True
    refine ⟨T, agentPosition e T (p3LA lab lb), fun i _ => ⟨?_, trivial⟩⟩
    rcases p3L_agents i with rfl | rfl
    · rfl
    · exact hT.symm

/-- **(b), variant `anonymous`**: the dormant model gathers on the path `0-1-2` with labels `0, 1`
(`path3InstanceAnon`, the twin witness for the label space `.team`). -/
theorem dormant_gathers_anonymous :
    ∃ u : (composeTStart axes_anonymous familyGoal false parts_anonymous).Algo,
      (composeTStart axes_anonymous familyGoal false parts_anonymous).admits u path3InstanceAnon ∧
        (composeTStart axes_anonymous familyGoal false parts_anonymous).Solves u path3InstanceAnon := by
  exact path3L_dormant_gathers parts_anonymous axes_anonymous familyGoal (fun i => i.val) 0
    rfl rfl rfl rfl
    (path3Anon_instanceOk parts_anonymous axes_anonymous rfl trivial rfl rfl rfl rfl rfl)

/-- **(b), variant `homonymous`**: the dormant model gathers on the path `0-1-2`. -/
theorem dormant_gathers_homonymous :
    ∃ u : (composeArbitraryTStart axes_homonymous familyGoal false parts_homonymous).withAdvice.Algo,
      (composeArbitraryTStart axes_homonymous familyGoal false parts_homonymous).withAdvice.admits u path3Instance ∧
        (composeArbitraryTStart axes_homonymous familyGoal false parts_homonymous).withAdvice.Solves u path3Instance := by
  obtain ⟨u, -, hs⟩ := path3_dormant_gathers parts_homonymous axes_homonymous familyGoal
    rfl rfl rfl rfl rfl rfl rfl rfl
    (path3_instanceOk parts_homonymous axes_homonymous rfl trivial rfl rfl rfl rfl rfl rfl)
  exact ⟨noAdvice (M := composeArbitraryTStart axes_homonymous familyGoal false parts_homonymous) u,
    path3_arbitraryInstanceOk parts_homonymous axes_homonymous rfl trivial rfl rfl rfl rfl rfl rfl,
    hs⟩

/-- **(b), variant `labelled`**: the dormant model gathers on the path `0-1-2`. -/
theorem dormant_gathers_labelled :
    ∃ u : (composeTStart axes_labelled familyGoal false parts_labelled).Algo,
      (composeTStart axes_labelled familyGoal false parts_labelled).admits u path3Instance ∧
        (composeTStart axes_labelled familyGoal false parts_labelled).Solves u path3Instance := by
  exact path3_dormant_gathers parts_labelled axes_labelled familyGoal
    rfl rfl rfl rfl rfl rfl rfl rfl
    (path3_instanceOk parts_labelled axes_labelled rfl
      (fun i j h => Fin.ext (Nat.succ_injective h)) rfl rfl rfl rfl rfl rfl)

end

end MobilityMatters.Assemble.GraphAgents.Compose
