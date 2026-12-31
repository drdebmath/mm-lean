module

public import MobilityMatters.Assemble.GraphAgents.Dynamic

@[expose] public section

/-!
# Family goals on dynamic graph-agent runs (hub task 383)

| Source | Lean name | Status |
|---|---|---|
| Dobrev2020Exploration, §2, p. 148 | `dynSystemC`, `Arbitrates`, `DynGoal.exploration` | DEFINED |
| Dobrev2020Exploration, Theorems 1–2, pp. 149–150 | `dobrevEnoughAgents`, `dobrevHomebaseLower` | STATED ONLY |
| Dobrev2020Exploration, §4, p. 154 | `dobrevAlgorithmOnePolynomial` | QUESTION |
| Ayoubi2026Online, §3, p. 4 | `DynGoal.treasureHunt` | DEFINED (shared engine's agent-0 goal) |
| Model sanity | `dynGoal_met`, `dynGoal_not_all` | PROVED on the admitted witnesses |

Dobrev §2 describes “feedback from the mutual-exclusion mechanism in vertices.”
Section 3, pp. 149–150, describes contention at a vertex for its outgoing ports.
Arbitration is per outgoing port, including when its edge is absent. Opposite
directions of an edge have independent ports. A collision loser stays and receives
a separate notification from the winner whose edge is absent. Collision feedback
is delivered at the next activation, where a synchronous agent can process it
before deciding its next move. The arrival report supplies the actual incoming port. The inherited pre-move
reverse-port map is hidden in this view.
The footprint's port numbers are adversarial and carry no sense of direction.
All schedules of round graphs and legal arbitration are quantified over; for
deterministic programs this includes the runs induced by adaptive adversaries.

As with `composeDyn`, the builders use fault-free steps and the co-located view.
The time reading for plain exploration counts rounds to coverage. For treasure hunt
it counts rounds to the first visit by agent 0. The plain builder retains the prior
engine's convention for out-of-range ports, whose neighbor values are not constrained
by the footprint. The collision builder keeps the agent in place on such a request.
The collision reports are supplied by
the environment, so the memory measure counts the program's working memory.
-/

namespace MobilityMatters.Assemble.GraphAgents.Compose

open MobilityMatters.Formalization
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Assumptions
open MobilityMatters.Specs

noncomputable section

/-- A family goal read on the positions and round graphs, shared by both dynamic engines. -/
structure DynGoal where
  read : Family.Termination.Meaning → (w : GraphAgentInstance) →
    ∀ {k : ℕ}, 0 < k → (ℕ → SimpleGraph (Fin w.n)) → (ℕ → Fin k → Fin w.n) → Prop
  holdsAt : Family.Termination.Meaning → (w : GraphAgentInstance) →
    ∀ {k : ℕ}, 0 < k → (ℕ → SimpleGraph (Fin w.n)) → (ℕ → Fin k → Fin w.n) → ℕ → Prop

/-- Exploration uses the actual round graphs. The plain time reading is coverage by round `t`. -/
def DynGoal.exploration : DynGoal where
  read := fun T _ {_} _ G pos => T.sel (Survey.DynamicExploration.Goal G pos)
    (Survey.DynamicExploration.TerminatingGoal G pos (fun cfg i => ∀ t, pos t i = cfg i))
    (Survey.DynamicExploration.PerpetualGoal G pos)
  holdsAt := fun T _ {_} _ G pos t => T.sel
    (MovesAlongEdges G pos ∧ TeamExploresBy pos t)
    (TeamExploresBy pos t ∧
      Survey.DynamicExploration.TerminatingGoal G pos (fun cfg i => ∀ s, pos s i = cfg i))
    (MovesAlongEdges G pos ∧ ∀ v s, ∃ r ≥ max s t, ∃ i, pos r i = v)

/-- The team's designated hunter is agent 0, as in `treasureHuntRead`. -/
def DynGoal.treasureHunt : DynGoal where
  read := fun _ w {_} hk _ pos => FindsTreasure (fun t => pos t ⟨0, hk⟩) w.treasure
  holdsAt := fun _ w {_} hk _ pos t => ∃ s ≤ t, pos s ⟨0, hk⟩ = w.treasure

theorem exploration_read_full (T : Family.Termination.Meaning) {a : GraphAgentAlgorithm}
    {w : GraphAgentInstance} (e : GraphAgentExecution a w) :
    DynGoal.exploration.read T w (Nat.lt_of_lt_of_le (by decide : 0 < 1) a.program.hagents)
      (fun t => ((toDynRunP e).adv t).extra) (fun t i => ((toDynRunP e).conf t i).1.1) ↔
      Family.DynamicExploration.Goal.readOf T e := Iff.rfl

def Parts.dynGoalTask (X : Parts) (graphs : GraphReading) (g : DynGoal)
    (a : GraphAgentAlgorithm) (w : GraphAgentInstance) : Prop :=
  a.program.agents = w.team ∧
    ((X.communication.isNone → a.program.Silent) ∧ X.DynRegBoundedOn graphs w a.program) ∧
    ∀ (h : a.program.agents = w.team) (e : DynRun a w),
      X.timing.predicate e.sched → e.conf 0 = X.dynInitialConf w a.program h →
      X.DynExecOk graphs w e →
      g.read X.termination w a.program.hagents (fun t => (e.adv t).extra)
        (fun t i => (e.conf t i).1.1)

def Parts.DynGoalTimeBound (X : Parts) (graphs : GraphReading) (g : DynGoal)
    (a : GraphAgentAlgorithm) (w : GraphAgentInstance)
    (h : a.program.agents = w.team) (t : ℕ) : Prop :=
  ∀ (e : DynRun a w), X.timing.predicate e.sched →
    e.conf 0 = X.dynInitialConf w a.program h → X.DynExecOk graphs w e →
    ∃ r ≤ execDelay e + t, g.holdsAt X.termination w a.program.hagents
      (fun s => (e.adv s).extra) (fun s i => (e.conf s i).1.1) r

/-- The collision-free dynamic model uses the existing engine and changes the goal and clock. -/
def composeDynGoal (axes : GraphAgentAxes) (goal : GraphAgentGoal) (graphs : GraphReading)
    (X : Parts) (g : DynGoal) : Model :=
  { composeDyn axes goal graphs X with
    goal := fun a w => X.dynGoalTask graphs g a.1 w
    Solves := fun a w => X.dynGoalTask graphs g a.1 w
    time := fun a w => leastTime (X.DynGoalTimeBound graphs g a.1 w)
    timeBounded := fun a w => ∃ h, ∃ t, X.DynGoalTimeBound graphs g a.1 w h t }

theorem composeDynGoal_engine (axes : GraphAgentAxes) (goal : GraphAgentGoal) (graphs : GraphReading)
    (X : Parts) (g : DynGoal) (a : (composeDynGoal axes goal graphs X g).Algo)
    (w : GraphAgentInstance) :
    ((composeDynGoal axes goal graphs X g).admits a w ↔ (composeDyn axes goal graphs X).admits a w) ∧
      (composeDynGoal axes goal graphs X g).bits a w = (composeDyn axes goal graphs X).bits a w :=
  ⟨Iff.rfl, rfl⟩

def composeUDynGoal (axes : GraphAgentAxes) (goal : GraphAgentGoal) (graphs : GraphReading)
    (X : Parts) (g : DynGoal) : Model :=
  (composeDynGoal axes goal graphs X g).teamFromInstance X.UniformAlgo
    (MobilityMatters.Formalization.Knowledge.nothing _)
    (fun u _ k => ⟨u.1.runAlgorithm k, runProgram_silent u.1 u.2 k⟩)

/-- Outcome of the previous move, as reported privately to the agent. -/
inductive DynMoveReport (P : Type) where
  | stayed
  | collision
  | absent
  | arrived (port : P)
  deriving DecidableEq

structure DynProgram where
  base : GraphAgentAlgorithm
  compute : ∀ D, Fin base.program.states →
    AgentSnap (Fin base.program.agents) (base.program.Mem D) (Fin D) ℕ ℕ →
    DynMoveReport (Fin D) → Fin base.program.states × base.program.Mem D × AgentAct (Fin D)

def DynProgram.Silent (p : DynProgram) : Prop :=
  ∀ D s v report, p.compute D s v report = p.compute D s (forgetOthers v) report

structure DynUniformProgram where
  base : GraphUniformProgram
  compute : ∀ D, Fin base.states → GraphUniformView (base.Mem D) (Fin D) ℕ ℕ →
    DynMoveReport (Fin D) → Fin base.states × base.Mem D × AgentAct (Fin D)

def DynUniformProgram.Silent (p : DynUniformProgram) : Prop :=
  ∀ D s v report, p.compute D s v report = p.compute D s {v with others := 0} report

def DynUniformProgram.run (p : DynUniformProgram) (k : ℕ) : DynProgram where
  base := p.base.runAlgorithm k
  compute := fun D s v report => p.compute D s (collapseView v) report

theorem DynUniformProgram.run_silent (p : DynUniformProgram) (h : p.Silent) (k : ℕ) :
    (p.run k).Silent := by
  intro D s v report
  change p.compute D s (collapseView v) report =
    p.compute D s (collapseView (forgetOthers v)) report
  exact (h D s (collapseView v) report).trans
    (congrArg (fun view => p.compute D s view report) (collapseView_forgetOthers v).symm)

/-- A graph and the adjudicator's chosen winner at each outgoing port. -/
structure PortArbitration (w : GraphAgentInstance) (k : ℕ) where
  graph : SimpleGraph (Fin w.n)
  winner : Fin w.n → Fin w.D → Option (Fin k)

def dynSystemC (w : GraphAgentInstance) (p : GraphAgentProgram) :
    Common.System (Fin p.agents) := by
  classical
  exact
    { Pos := Fin w.n × DynMoveReport (Fin w.D)
      Light := (dynSystem w p).Light
      Snap := (dynSystem w p).Snap × DynMoveReport (Fin w.D)
      Act := AgentAct (Fin w.D)
      Adv := AgentEnv (Fin w.n) ℕ (PortArbitration w p.agents)
      look := fun env c i =>
        let view := (dynSystem w p).look ⟨env.board, env.extra.graph⟩
          (fun j => ((c j).1.1, (c j).2)) i
        ({ view with arrival := id }, (c i).1.2)
      move := fun env c i action =>
        let v := (c i).1.1
        match action with
        | .stay | .terminate => (v, .stayed)
        | .leave q =>
          if q.val < w.G.degree v then
            if env.extra.winner v q = some i then
              if env.extra.graph.Adj v (w.G.nbr v q) then (w.G.nbr v q, .arrived (w.G.rev v q))
              else (v, .absent)
            else (v, .collision)
          else (v, .stayed) }

def dynAlgorithmC (p : DynProgram) (w : GraphAgentInstance) :
    Common.Algorithm (dynSystemC w p.base.program) p.base.program.stateType where
  init := p.base.program.init
  initLight := p.base.program.initLight w.D
  compute := fun s v =>
    let out := p.compute w.D s v.1 v.2
    (out.1, {out.2.1 with label := v.1.own.label}, out.2.2)

abbrev DynRunC (p : DynProgram) (w : GraphAgentInstance) :=
  Common.RelaxedExecution (dynSystemC w p.base.program) (dynAlgorithmC p w)

def DynRunC.position {p : DynProgram} {w : GraphAgentInstance}
    (e : DynRunC p w) (t : ℕ) (i : Fin p.base.program.agents) : Fin w.n :=
  (e.conf t i).1.1.1

def DynRunC.graphs {p : DynProgram} {w : GraphAgentInstance} (e : DynRunC p w) :
    ℕ → SimpleGraph (Fin w.n) := fun t => (e.adv t).extra.graph

def DynRunC.requests {p : DynProgram} {w : GraphAgentInstance} (e : DynRunC p w)
    (t : ℕ) (v : Fin w.n) (q : Fin w.D) (i : Fin p.base.program.agents) : Prop :=
  i ∈ e.sched t ∧ e.position t i = v ∧
    ((dynAlgorithmC p w).compute (e.conf t i).2
      ((dynSystemC w p.base.program).look (e.adv t) (fun j => (e.conf t j).1) i)).2.2 = .leave q

/-- Every requested valid port awards a winner from its actual requesters.
Unrequested ports have no effect on the step. Arbitration does not enter the current Look. -/
def Arbitrates {p : DynProgram} {w : GraphAgentInstance} (e : DynRunC p w) : Prop :=
  ∀ t v q, q.val < w.G.degree v → (∃ i, e.requests t v q i) →
    ∃ i, (e.adv t).extra.winner v q = some i ∧ e.requests t v q i

/-- For any computed requests, every requested port can be assigned a legal winner. -/
theorem portArbitration_exists {w : GraphAgentInstance} {k : ℕ}
    (requests : Fin w.n → Fin w.D → Fin k → Prop) :
    ∃ winner : Fin w.n → Fin w.D → Option (Fin k),
      ∀ v q, (∃ i, requests v q i) → ∃ i, winner v q = some i ∧ requests v q i := by
  classical
  refine ⟨fun v q => if h : ∃ i, requests v q i then some (Classical.choose h) else none, ?_⟩
  intro v q h
  exact ⟨Classical.choose h, dite_eq_left h, Classical.choose_spec h⟩

def Parts.dynInitialConfC (X : Parts) (w : GraphAgentInstance) (p : DynProgram)
    (h : p.base.program.agents = w.team) :
    Common.Configuration (dynSystemC w p.base.program) p.base.program.stateType :=
  fun i =>
    let c := X.dynInitialConf w p.base.program h i
    (((c.1.1, .stayed), c.1.2), c.2)

def Parts.DynExecOkC (X : Parts) (graphs : GraphReading) (w : GraphAgentInstance)
    {p : DynProgram} (e : DynRunC p w) : Prop :=
  Common.NoFaults e ∧ (X.nodeMemory.isNone → ∀ t v, (e.adv t).board v = 0) ∧
    (X.start.isSimultaneous → e.sched 0 = Set.univ) ∧ graphs w e.graphs ∧ Arbitrates e

/-- Every step of a fault-free run stays or uses an edge of its current snapshot. -/
theorem DynRunC.movesAlongEdges {p : DynProgram} {w : GraphAgentInstance} (e : DynRunC p w)
    (h : Common.NoFaults e) : MovesAlongEdges e.graphs e.position := by
  classical
  intro t i
  have hs : e.conf (t + 1) i = _ := h t i
  by_cases ha : i ∈ e.sched t
  · have he := Common.step_active_position (dynSystemC w p.base.program) (dynAlgorithmC p w)
        (e.sched t) (e.adv t) (e.conf t) ha
    rw [DynRunC.position, hs, he]
    change ((dynSystemC w p.base.program).move (e.adv t) (fun j => (e.conf t j).1) i _).1 =
      e.position t i ∨ (e.graphs t).Adj (e.position t i)
        (((dynSystemC w p.base.program).move (e.adv t) (fun j => (e.conf t j).1) i _).1)
    generalize ((dynAlgorithmC p w).compute (e.conf t i).2
      ((dynSystemC w p.base.program).look (e.adv t) (fun j => (e.conf t j).1) i)).2.2 = a
    cases a with
    | stay | terminate => exact Or.inl rfl
    | leave q =>
      simp only [dynSystemC]
      split_ifs with hq hw hg
      · exact Or.inr hg
      all_goals exact Or.inl rfl
  · exact Or.inl (congrArg (fun c => c.1.1.1)
      (hs.trans (Common.step_inactive _ _ _ _ _ ha)))

/-- The working memories attained in admitted runs, measured as in the plain engine. -/
def Parts.dynMemorySamplesC (X : Parts) (graphs : GraphReading) (w : GraphAgentInstance)
    (p : DynProgram) :
    Set (Fin p.base.program.states × Fin p.base.program.dataStates × Option (Fin w.D) ×
      p.base.program.Reg) :=
  {m | ∃ (h : p.base.program.agents = w.team) (e : DynRunC p w) (t : ℕ)
      (i : Fin p.base.program.agents),
    X.timing.predicate e.sched ∧ e.conf 0 = X.dynInitialConfC w p h ∧ X.DynExecOkC graphs w e ∧
      ((e.conf t i).2, (e.conf t i).1.2.mem.data, (e.conf t i).1.2.mem.entry,
        (e.conf t i).1.2.reg) = m}

def Parts.dynRegSizesC (X : Parts) (graphs : GraphReading) (w : GraphAgentInstance)
    (p : DynProgram) : Set ℕ :=
  (fun m => p.base.program.regBits m.2.2.2) '' X.dynMemorySamplesC graphs w p

def Parts.dynInstanceBitsC (X : Parts) (graphs : GraphReading) (w : GraphAgentInstance)
    (p : DynProgram) : ℕ := by
  classical
  let memory := (Finset.univ : Finset
    (Fin p.base.program.states × Fin p.base.program.dataStates × Option (Fin w.D))).filter
      (fun m => ∃ r, (m.1, m.2.1, m.2.2, r) ∈ X.dynMemorySamplesC graphs w p)
  exact Nat.clog 2 memory.card + sSup (X.dynRegSizesC graphs w p)

def Parts.dynGoalTaskC (X : Parts) (graphs : GraphReading) (g : DynGoal)
    (p : DynProgram) (w : GraphAgentInstance) : Prop :=
  p.base.program.agents = w.team ∧
    ((X.communication.isNone → p.Silent) ∧ BddAbove (X.dynRegSizesC graphs w p)) ∧
    ∀ (h : p.base.program.agents = w.team) (e : DynRunC p w),
      X.timing.predicate e.sched → e.conf 0 = X.dynInitialConfC w p h →
      X.DynExecOkC graphs w e → g.read X.termination w p.base.program.hagents e.graphs e.position

def Parts.DynGoalTimeBoundC (X : Parts) (graphs : GraphReading) (g : DynGoal)
    (p : DynProgram) (w : GraphAgentInstance)
    (h : p.base.program.agents = w.team) (t : ℕ) : Prop :=
  ∀ (e : DynRunC p w), X.timing.predicate e.sched →
    e.conf 0 = X.dynInitialConfC w p h → X.DynExecOkC graphs w e →
    ∃ r ≤ execDelay e + t, g.holdsAt X.termination w p.base.program.hagents e.graphs e.position r

def composeDynGoalC (axes : GraphAgentAxes) (goal : GraphAgentGoal) (graphs : GraphReading)
    (X : Parts) (g : DynGoal) : Model where
  assumptions := axesToAssumptions axes goal
  World := GraphAgentInstance
  Algo := {p : DynProgram // X.communication.isNone → p.Silent}
  goal p w := X.dynGoalTaskC graphs g p.1 w
  Solves p w := X.dynGoalTaskC graphs g p.1 w
  team w := w.team
  size w := instanceSize w
  edges w := instanceEdges w
  degree w := w.D
  diameter w := graphDiameter w.H
  agents p := p.1.base.program.agents
  teamAt _ w := w.team
  colours p := p.1.base.program.dataStates
  bits p w := X.dynInstanceBitsC graphs w p.1
  time p w := leastTime (X.DynGoalTimeBoundC graphs g p.1 w)
  admits p w := w.team = p.1.base.program.agents ∧ X.instanceOk axes w
  timeBounded p w := ∃ h, ∃ t, X.DynGoalTimeBoundC graphs g p.1 w h t

def composeUDynGoalC (axes : GraphAgentAxes) (goal : GraphAgentGoal) (graphs : GraphReading)
    (X : Parts) (g : DynGoal) : Model :=
  (composeDynGoalC axes goal graphs X g).teamFromInstance
    {p : DynUniformProgram // X.communication.isNone → p.Silent}
    (MobilityMatters.Formalization.Knowledge.nothing _)
    (fun u _ k => ⟨u.1.run k, fun h => u.1.run_silent (u.2 h) k⟩)

theorem composeUDynGoalC_admits (axes : GraphAgentAxes) (goal : GraphAgentGoal)
    (graphs : GraphReading) (X : Parts) (g : DynGoal) (u : (composeUDynGoalC axes goal graphs X g).Algo)
    (w : GraphAgentInstance) : (composeUDynGoalC axes goal graphs X g).admits u w ↔
      X.instanceOk axes w := by
  change (w.team = max 1 w.team ∧ X.instanceOk axes w) ↔ _
  simp [Nat.max_eq_right w.hteam]

/-- Dobrev, Theorem 1, p. 149, in the engine's port-numbered model. -/
def dobrevEnoughAgents (M : Model) : Prop :=
  ClaimT M (.atLeast fun w => 2 * M.edges w + 1 - M.size w) .finite .finite .finite

/-- Dobrev, Theorem 2, p. 150, in the engine's model, restricted to its rooted starts. -/
def dobrevHomebaseLower (M : Model) (homebase : M.World → Prop) : Prop :=
  QuestionOnT M homebase (.atMost fun w => M.edges w - M.size w) .finite .finite .finite

/-- Dobrev, §4, p. 154. This question takes an implementation of Algorithm 1 as a parameter. -/
def dobrevAlgorithmOnePolynomial (M : Model) (alg : M.Algo) : Prop :=
  ∃ d : ℕ, TimeHoldsOn M
    (fun w => M.admits alg w ∧ M.teamAt alg w = 2 * M.edges w + 1 - M.size w)
    (.bigO fun w => M.size w ^ d) alg

/-- One node, without any ports. -/
def dynamicGoalOneNode : GraphAgentInstance where
  n := 1
  D := 0
  G :=
    { degree := fun _ => 0
      degree_le := fun _ => le_rfl
      nbr := fun _ q => Fin.elim0 q
      nbr_inj := fun _ q => Fin.elim0 q
      rev := fun _ q => Fin.elim0 q
      rev_valid := fun _ q => Fin.elim0 q
      rev_spec := fun _ q => Fin.elim0 q }
  H := ⊥
  hAdj := inferInstance
  compat := by decide
  team := 1
  hteam := le_rfl
  start := fun _ => 0
  labels := fun _ => 0
  blackHole := 0
  goodCount := 1
  hgoodCount := le_rfl
  weights := fun _ => 0
  treasure := 0

/-- The two-node path with all agents starting at the same endpoint. -/
def dynamicGoalStuckPath : GraphAgentInstance :=
  { ComposeFacts.twoPathInstance with start := fun _ => (0 : Fin 2) }

/-- The uniform algorithm that stays and keeps its memory. -/
def idleDynUniform : DynUniformProgram where
  base :=
    { states := 1, hstates := le_rfl, dataStates := 1, hdata := le_rfl
      init := 0
      initLight := fun _ => ⟨⟨none, 0⟩, none, ()⟩
      compute := fun _ _ snap => (0, snap.own, .stay)
      output := fun _ => ⟨fun _ _ => ⟨none, none, none, none⟩⟩ }
  compute := fun _ _ snap _ => (0, snap.own, .stay)

private theorem idleDynUniform_silent : idleDynUniform.Silent := fun _ _ _ _ => rfl

def idleDynRunC (X : Parts) (w : GraphAgentInstance) :
    DynRunC (idleDynUniform.run w.team) w where
  conf := fun _ => X.dynInitialConfC w (idleDynUniform.run w.team) (Nat.max_eq_right w.hteam)
  sched := fun _ => Set.univ
  adv := fun _ => ⟨fun _ => 0, ⟨w.H, fun _ _ => none⟩⟩

private theorem idleDynRunC_ok (X : Parts) (w : GraphAgentInstance) (hH : w.H.Connected) :
    X.DynExecOkC (dynamicsReading .oneInterval) w (idleDynRunC X w) := by
  refine ⟨?_, fun _ _ _ => rfl, fun _ => rfl, dynamicsReading_full _ w hH, ?_⟩
  · intro t i
    show _ = Common.step _ _ (Set.univ) _ _ i
    rw [Common.step, ite_eq_left (Set.mem_univ i)]
    rfl
  · rintro t v q _ ⟨i, _, _, hi⟩
    cases hi

/-- The idle program explores the one-node world whenever it is admitted by the parts. -/
theorem dynGoal_met (axes : GraphAgentAxes) (X : Parts)
    (hT : X.termination = Family.Termination.Return.meaning)
    (hw : X.instanceOk axes dynamicGoalOneNode) :
    let M := composeUDynGoalC axes dynamicExplorationGoal (dynamicsReading .oneInterval) X
      DynGoal.exploration
    ∃ u : M.Algo, ∃ w : M.World, M.admits u w ∧ M.Solves u w := by
  dsimp only
  let u := (⟨idleDynUniform, fun _ => idleDynUniform_silent⟩ :
    {p : DynUniformProgram // X.communication.isNone → p.Silent})
  refine ⟨u, dynamicGoalOneNode, (composeUDynGoalC_admits _ _ _ _ _ _ _).2 hw, ?_⟩
  change X.dynGoalTaskC (dynamicsReading .oneInterval) DynGoal.exploration
    (idleDynUniform.run dynamicGoalOneNode.team) dynamicGoalOneNode
  refine ⟨rfl, ⟨fun _ => idleDynUniform.run_silent idleDynUniform_silent _, ?_⟩, ?_⟩
  · refine ⟨0, ?_⟩
    rintro b ⟨m, _, rfl⟩
    exact Nat.le_refl 0
  · intro h e _ _ he
    rw [hT]
    change MovesAlongEdges e.graphs e.position ∧ ∃ t, TeamExploresBy e.position t
    exact ⟨e.movesAlongEdges he.1, 0, fun v => ⟨0, le_rfl, (0 : Fin 1),
      Subsingleton.elim (α := Fin 1) _ v⟩⟩

/-- An admitted idle program fails on the two-node path from its co-located start. -/
theorem dynGoal_not_all (axes : GraphAgentAxes) (X : Parts)
    (hT : X.termination = Family.Termination.Return.meaning)
    (hSync : X.timing = Model.Timing.Sync.meaning)
    (hw : X.instanceOk axes dynamicGoalStuckPath) :
    let M := composeUDynGoalC axes dynamicExplorationGoal (dynamicsReading .oneInterval) X
      DynGoal.exploration
    ∃ u : M.Algo, ∃ w : M.World, M.admits u w ∧ ¬ M.Solves u w := by
  dsimp only
  let u := (⟨idleDynUniform, fun _ => idleDynUniform_silent⟩ :
    {p : DynUniformProgram // X.communication.isNone → p.Silent})
  refine ⟨u, dynamicGoalStuckPath, (composeUDynGoalC_admits _ _ _ _ _ _ _).2 hw, ?_⟩
  change ¬ X.dynGoalTaskC (dynamicsReading .oneInterval) DynGoal.exploration
    (idleDynUniform.run dynamicGoalStuckPath.team) dynamicGoalStuckPath
  rintro ⟨_, _, h⟩
  have hf := h (Nat.max_eq_right dynamicGoalStuckPath.hteam) (idleDynRunC X dynamicGoalStuckPath)
    (by rw [hSync]; exact fun _ => rfl) rfl (idleDynRunC_ok X _ ComposeFacts.twoPath_connected)
  rw [hT] at hf
  obtain ⟨_, t, ht⟩ := (show MovesAlongEdges _ _ ∧ ∃ t, TeamExploresBy _ t from hf)
  obtain ⟨s, _, i, hi⟩ := ht (1 : Fin 2)
  exact (by decide : (0 : Fin 2) ≠ 1) hi

#print axioms exploration_read_full
#print axioms composeDynGoal_engine
#print axioms portArbitration_exists
#print axioms DynRunC.movesAlongEdges
#print axioms dynGoal_met
#print axioms dynGoal_not_all

end

end MobilityMatters.Assemble.GraphAgents.Compose
