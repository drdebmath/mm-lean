module

public import MobilityMatters.Assemble.GraphAgents.DelayCreatedAtStart
public import MobilityMatters.Assemble.GraphAgents.ComposeFacts
public import MobilityMatters.Survey.Rendezvous.Models.Common
public import MobilityMatters.Survey.Rendezvous.Shared.SoloRunBridge

@[expose] public section

/-!
# Rendezvous of agents that appear only at their start round: model and engine bridge (hub task #7305)

NOT GENERATED. A hand-written model over the accepted graph-agent engine.

**The sources.** [Dessmark2006Deterministic] §1.1 (PDF p.2): "The agent that starts earlier and
happens to visit the starting node of the later agent before the startup of this later agent, is
not aware of this fact, i.e, we assume that agents are created at their startup time and not waiting
in the node before it"; the cost is counted "since the startup of the later agent".
[Pattanayak2026Rendezvous] §1.2 (PDF p.2): "An agent does not exist in the graph before its start."

**The model** `composeStartup` is `composeDelay` with three changes.

1. *A dormant agent is invisible* (`hideDormant`, `stepS`): the view of an awake agent has the
   co-located agents that are awake, and their number, only.
2. *A meeting counts only when both agents exist*: `Parts.readC` and `Parts.holdsAtC` of
   `DelayCreatedAtStart.lean` (rounds `r ≥ execDelay e`); the time is counted from `execDelay e`.
3. *Registers are bounded per instance and delay*, as the coordinator ruled for `Parts.taskC`
   (4 Dec 2026): the agents of the sources count steps from their own start.

**Why not `composeDelayC`.** That arm has changes 2 and 3 but not 1. `Silent` forgets only the
field `others`; the field `extra`, the number of agents at the node, counts the dormant ones, and
the programs of the accepted rows read it (`SoloRun.soloProgram`: "stay if `2 ≤ extra`"), so they stop on a dormant agent.

| Item | Lean name | Status |
|---|---|---|
| model | `composeStartup` | DEFINED (fault-free variants with a delayed synchronous start) |
| with all agents awake the step is the engine's | `stepS_of_all` | PROVED |
| synchronous lower bounds carry over | `needsOmegaTimeT_startup` | PROVED |
| a solo meeting bound gives a solver and its time | `instance_startup` | PROVED |
| runs exist for all wake-up rounds; the idle program fails | `runS`, `idle_not_taskS` | PROVED |
-/

namespace MobilityMatters.Survey.Rendezvous.Shared.Startup

open MobilityMatters.Common MobilityMatters.Formalization MobilityMatters.Graphs
  MobilityMatters.Graphs.AgentsRound MobilityMatters.Schedule
  MobilityMatters.Assemble.GraphAgents MobilityMatters.Assemble.GraphAgents.Compose
  MobilityMatters.Assemble.GraphAgentsDelay MobilityMatters.Survey.Rendezvous.Models
  MobilityMatters.Survey.Rendezvous.Shared.SoloRun

noncomputable section

/-! ## The step with dormant agents hidden -/

/-- The view `v` of agent `i` without the agents outside `A` (the dormant ones). -/
def hideDormant (w : GraphAgentInstance) (p : GraphAgentProgram) (A : Set (Fin p.agents))
    (c : Fin p.agents → Fin w.n × p.Mem w.D) (i : Fin p.agents)
    (v : AgentSnap (Fin p.agents) (p.Mem w.D) (Fin w.D) ℕ ℕ) :
    AgentSnap (Fin p.agents) (p.Mem w.D) (Fin w.D) ℕ ℕ := by
  classical
  exact { v with
    others := fun a => if a ∈ A then v.others a else none
    extra := (@Finset.filter _ (fun a => a ∈ A ∧ @Eq (Fin w.n) (c a).1 (c i).1)
      (fun _ => Classical.propDecidable _) Finset.univ).card }

/-- **One round**: the agents of `A` are awake and act on the view without dormant agents; the
others do nothing. -/
def stepS (w : GraphAgentInstance) (p : GraphAgentProgram) (A : Set (Fin p.agents))
    (adv : (graphAgentSystem w p).Adv) (c : GraphAgentConf w p) : GraphAgentConf w p := by
  classical
  exact fun i =>
    if i ∈ A then
      let out := (p.toAlgorithm w).compute (c i).2
        (hideDormant w p A (fun j => (c j).1) i
          ((graphAgentSystem w p).look adv (fun j => (c j).1) i))
      (((graphAgentSystem w p).move adv (fun j => (c j).1) i out.2.2, out.2.1), out.1)
    else c i

/-- When every agent is awake nothing is hidden. -/
theorem hideDormant_of_all {w : GraphAgentInstance} {p : GraphAgentProgram}
    {A : Set (Fin p.agents)} (hA : ∀ a, a ∈ A) (adv : (graphAgentSystem w p).Adv)
    (c : Fin p.agents → (graphAgentSystem w p).Pos × (graphAgentSystem w p).Light)
    (i : Fin p.agents) :
    hideDormant w p A c i ((graphAgentSystem w p).look adv c i) =
      (graphAgentSystem w p).look adv c i := by
  classical
  have h1 : ∀ v : AgentSnap (Fin p.agents) (p.Mem w.D) (Fin w.D) ℕ ℕ,
      (@Finset.filter _ (fun a => a ∈ A ∧ @Eq (Fin w.n) (c a).1 (c i).1)
        (fun _ => Classical.propDecidable _) Finset.univ).card = v.extra →
      hideDormant w p A c i v = v := by
    intro v hv
    have h2 : (fun a => if a ∈ A then v.others a else none) = v.others :=
      funext fun a => ite_eq_left (hA a)
    unfold hideDormant
    cases v
    simp only [AgentSnap.mk.injEq, true_and, and_true]
    exact ⟨h2, hv⟩
  refine h1 _ ?_
  show _ = (@Finset.filter _ (fun a => @Eq (Fin w.n) (c a).1 (c i).1)
    (fun _ => instDecidableEqFin w.n _ _) Finset.univ).card
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hA a]

/-- **When every agent is awake the round is the round of the engine.** -/
theorem stepS_of_all {w : GraphAgentInstance} {p : GraphAgentProgram}
    {A : Set (Fin p.agents)} (hA : ∀ a, a ∈ A) (adv : (graphAgentSystem w p).Adv)
    (c : GraphAgentConf w p) :
    stepS w p A adv c = Common.step (graphAgentSystem w p) (p.toAlgorithm w) A adv c := by
  funext i
  unfold stepS Common.step
  simp only [hA i, ite_true]
  rw [hideDormant_of_all hA]

/-! ## The readings and the model -/

/-- The admitted runs: every agent follows `stepS`, and the nodes hold nothing if they have no
memory. (No faults, no global view, no simultaneous start: the variants this model serves.) -/
def execOkS (X : Parts) (w : GraphAgentInstance) {p : GraphAgentProgram}
    (e : Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w)) : Prop :=
  (∀ t, e.conf (t + 1) = stepS w p (e.sched t) (e.adv t) (e.conf t)) ∧
    (X.nodeMemory.isNone → ∀ t v, (e.adv t).board v = 0)

/-- The registers held on the runs of delay `τ`. -/
def usedRegsS (X : Parts) (w : GraphAgentInstance) (p : GraphAgentProgram) (τ : ℕ) : Set p.Reg :=
  {r | ∃ (h : p.agents = w.team)
      (e : Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w))
      (t : ℕ) (i : Fin p.agents),
      IsDelayedFSync e.sched ∧ execDelay e = τ ∧ e.conf 0 = X.initialConf w p h ∧
        execOkS X w e ∧ (e.conf t i).1.2.reg = r}

/-- The memory contents taken on the delayed runs. -/
def usedMemoryS (X : Parts) (w : GraphAgentInstance) (p : GraphAgentProgram) :
    Finset (Fin p.states × Fin p.dataStates × Option (Fin w.D)) := by
  classical
  exact Finset.univ.filter fun x =>
    ∃ (h : p.agents = w.team)
      (e : Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w))
      (t : ℕ) (i : Fin p.agents),
      IsDelayedFSync e.sched ∧ e.conf 0 = X.initialConf w p h ∧ execOkS X w e ∧
        ((e.conf t i).2, (e.conf t i).1.2.mem.data, (e.conf t i).1.2.mem.entry) = x

/-- **The task**: the two agents meet, while both exist, on every admitted delayed run; the
registers are bounded per instance and delay. -/
def taskS (X : Parts) (a : GraphAgentAlgorithm) (w : GraphAgentInstance) : Prop :=
  a.program.agents = w.team ∧
    ((X.communication.isNone → a.program.Silent) ∧
      ∀ τ, BddAbove (a.program.regBits '' usedRegsS X w a.program τ)) ∧
    (X.goal.isExploration → w.team = 1) ∧
    (X.goal.isRendezvous → w.team = 2) ∧
    ∀ (h : a.program.agents = w.team) (e : GraphAgentExecution a w),
      IsDelayedFSync e.sched → e.conf 0 = X.initialConf w a.program h → execOkS X w e →
        X.readC a w e

/-- **The time bound**: a meeting, while both agents exist, within `t` rounds of the later start. -/
def TimeBoundS (X : Parts) (a : GraphAgentAlgorithm) (w : GraphAgentInstance)
    (h : a.program.agents = w.team) (t : ℕ) : Prop :=
  ∀ (e : GraphAgentExecution a w),
    IsDelayedFSync e.sched → e.conf 0 = X.initialConf w a.program h → execOkS X w e →
      ∃ r ≤ execDelay e + t, X.holdsAtC e r

/-- **The delayed rendezvous model in which an agent appears only at its start round.** The memory
measure takes all delays together, as in `composeDelayC`. -/
def composeStartup (axes : GraphAgentAxes) (goal : GraphAgentGoal) (X : Parts) : Model :=
  { composeDelay axes goal X with
    goal := fun alg w => taskS X alg.1 w
    Solves := fun alg w => taskS X alg.1 w
    bits := fun alg w =>
      X.knowledge.control (programBits alg.1.program) (usedMemoryS X w alg.1.program).card +
        sSup (alg.1.program.regBits '' ⋃ τ, usedRegsS X w alg.1.program τ)
    time := fun alg w => leastTime (TimeBoundS X alg.1 w)
    timeBounded := fun alg w => ∃ h : alg.1.program.agents = w.team, ∃ t, TimeBoundS X alg.1 w h t }

/-! ## Synchronous lower bounds carry over -/

section lower

variable {axes : GraphAgentAxes} (htime : axes.timing = .sync) (hfaults : axes.faults = .none)
  (hglob : (communicationOf axes.communication).glob = false)
include htime hfaults hglob

/-- An admitted synchronous run of the engine is an admitted run of delay `0`. -/
theorem execOkS_of_sync {w : GraphAgentInstance} {p : GraphAgentProgram}
    {h : p.agents = w.team}
    {e : Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w)}
    (hT : (partsOf axes familyGoal).timing.predicate e.sched)
    (hok : (partsOf axes familyGoal).execOk axes w h e) :
    IsFSync e.sched ∧ execOkS (partsOf axes familyGoal) w e := by
  have hF : IsFSync e.sched := by
    have hT' : (timingOf axes.timing).predicate e.sched := hT
    rw [htime] at hT'; exact hT'
  refine ⟨hF, fun t => ?_, hok.2.1⟩
  rw [stepS_of_all (fun a => by rw [hF t]; exact Set.mem_univ a)]
  exact funext (execOk_noFaults hfaults hok hglob t)

/-- A solver of the model solves the synchronous task. -/
theorem taskS_graphTask {a : GraphAgentAlgorithm} {w : GraphAgentInstance}
    (h : taskS (partsOf axes familyGoal) a w) :
    (partsOf axes familyGoal).graphTask axes a w
      (fun e => (partsOf axes familyGoal).read a w e) := by
  obtain ⟨h1, ⟨h2, h3⟩, h4, h5, h6⟩ := h
  refine ⟨h1, ⟨h2, ?_⟩, h4, h5, fun h' e hT h0 hok => ?_⟩
  · refine (h3 0).mono (Set.image_mono ?_)
    rintro r ⟨h', e, t, i, hT, h0, hok, -, -, hr⟩
    obtain ⟨hF, hS⟩ := execOkS_of_sync htime hfaults hglob hT hok
    exact ⟨h', e, t, i, isDelayedFSync_of_FSync hF, execDelay_of_FSync e hF, h0, hS, hr⟩
  · obtain ⟨hF, hS⟩ := execOkS_of_sync htime hfaults hglob hT hok
    exact Parts.readC_meets _ (h6 h' e (isDelayedFSync_of_FSync hF) h0 hS)

/-- A time bound of the model is one of the synchronous model. -/
theorem TimeBoundS.sync {a : GraphAgentAlgorithm} {w : GraphAgentInstance}
    {h : a.program.agents = w.team} {t : ℕ} (ht : TimeBoundS (partsOf axes familyGoal) a w h t) :
    (partsOf axes familyGoal).TimeBound axes a w h t := by
  intro e hT h0 hok
  obtain ⟨hF, hS⟩ := execOkS_of_sync htime hfaults hglob hT hok
  obtain ⟨r, hr, -, hh⟩ := ht e (isDelayedFSync_of_FSync hF) h0 hS
  exact ⟨r, hr, hh⟩

/-- **The lower bounds of the synchronous model carry over** to the model in which an agent
appears only at its start round: its goal is harder to meet. -/
theorem needsOmegaTimeT_startup
    (f : (composeStartup axes familyGoal (partsOf axes familyGoal)).World → ℕ)
    (P : (composeStartup axes familyGoal (partsOf axes familyGoal)).World → Prop)
    (h : NeedsOmegaTimeT (composeArbitrary axes familyGoal false (partsOf axes familyGoal)) f P) :
    NeedsOmegaTimeT (composeStartup axes familyGoal (partsOf axes familyGoal)) f P := by
  classical
  intro alg hsol
  obtain ⟨c, hc, hN⟩ := h alg fun w hw hP =>
    taskS_graphTask htime hfaults hglob (hsol w hw hP)
  refine ⟨c, hc, fun N => ?_⟩
  obtain ⟨w, hw, hP, hNf, hor⟩ := hN N
  refine ⟨w, hw, hP, hNf, ?_⟩
  by_cases hb : (composeStartup axes familyGoal (partsOf axes familyGoal)).timeBounded alg w
  · right
    obtain ⟨hteam, hex⟩ := hb
    have hspec : TimeBoundS (partsOf axes familyGoal) alg.1 w hteam
        (leastTime (TimeBoundS (partsOf axes familyGoal) alg.1 w)) := by
      unfold leastTime
      rw [dite_eq_left hteam, dite_eq_left hex]
      exact Nat.find_spec hex
    have hsync := hspec.sync htime hfaults hglob
    rcases hor with hor | hor
    · exact absurd ⟨hteam, _, hsync⟩ hor
    · have hle := leastTime_le (B := (partsOf axes familyGoal).TimeBound axes alg.1 w) hteam _ hsync
      have h2 : f w ≤ c * leastTime ((partsOf axes familyGoal).TimeBound axes alg.1 w) + c := hor
      show f w ≤ c * leastTime (TimeBoundS (partsOf axes familyGoal) alg.1 w) + c
      exact h2.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hle) _)
  · exact Or.inl hb

end lower

/-! ## The engine bridge -/

/-- One step of the solo run of a rule. -/
def soloStep {St : Type} (dec : Rule St) {V : Type*} {D : ℕ} (G : PortGraph V D) (lab : ℕ)
    (x : V × St) : V × St :=
  (actTo G x.1 (dec lab D (G.degree x.1) (arrivalAt G x.1) x.2).2,
    (dec lab D (G.degree x.1) (arrivalAt G x.1) x.2).1)

/-- The solo run after `k` own rounds. -/
def solo {St : Type} (dec : Rule St) (init : St) {V : Type*} {D : ℕ} (G : PortGraph V D)
    (lab : ℕ) (s : V) (k : ℕ) : V × St := (soloStep dec G lab)^[k] (s, init)

section bridge

variable {St : Type} [Denumerable St] (init : St) (dec : Rule St) {w : GraphAgentInstance}

/-- The program does not read the memories of the other agents. -/
theorem soloProgram_silent : (soloProgram init dec).Silent := fun _ _ _ => rfl

/-- One round of an agent that sees nobody: one solo step. -/
theorem stepS_walk (A : Set (Fin (soloProgram init dec).agents))
    (adv : (graphAgentSystem w (soloProgram init dec)).Adv)
    (c : GraphAgentConf w (soloProgram init dec)) (i : Fin (soloProgram init dec).agents)
    (hi : i ∈ A) (lab : ℕ) (hl : (c i).1.2.label = some lab)
    (hx : ∀ a ∈ A, (c a).1.1 = (c i).1.1 → a = i) :
    stateAt init dec (stepS w (soloProgram init dec) A adv c) i =
      soloStep dec w.G lab (stateAt init dec c i) := by
  classical
  set v := hideDormant w (soloProgram init dec) A (fun j => (c j).1) i
    ((graphAgentSystem w (soloProgram init dec)).look adv (fun j => (c j).1) i) with hv
  have hex : v.extra < 2 := by
    have h1 : v.extra = (@Finset.filter _ (fun a => a ∈ A ∧ @Eq (Fin w.n) (c a).1.1 (c i).1.1)
        (fun _ => Classical.propDecidable _) Finset.univ).card := by
      rw [hv]; unfold hideDormant; rfl
    rw [h1]
    refine Nat.lt_succ_of_le (Finset.card_le_one.2 fun x hx' y hy' => ?_)
    replace hx' := (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).1 hx'
    replace hy' := (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).1 hy'
    rw [hx x hx'.2.1 hx'.2.2, hx y hy'.2.1 hy'.2.2]
  have hc : (soloProgram init dec).compute w.D (c i).2 v =
      (⟨0, (soloProgram init dec).hstates⟩, { (c i).1.2 with
          reg := (Encodable.encode (dec lab w.D (w.G.degree (c i).1.1) (arrivalAt w.G (c i).1.1)
            (Denumerable.ofNat St (c i).1.2.reg)).1 : ℕ) },
        (dec lab w.D (w.G.degree (c i).1.1) (arrivalAt w.G (c i).1.1)
          (Denumerable.ofNat St (c i).1.2.reg)).2) := by
    have h1 : v.own.label.getD 0 = lab := by
      change (c i).1.2.label.getD 0 = lab
      rw [hl]; rfl
    refine (ite_eq_right (by omega)).trans ?_
    rw [h1]
    rfl
  unfold stateAt stepS
  simp only [hi, ite_true]
  rw [← hv]
  simp only [GraphAgentProgram.toAlgorithm, GraphAgentProgram.computeFixed, hc]
  unfold soloStep
  rw [Denumerable.ofNat_encode, solo_move_eq]

/-- An awake agent that sees another awake agent at its node stays there for good. -/
theorem stepS_still (A : Set (Fin (soloProgram init dec).agents))
    (adv : (graphAgentSystem w (soloProgram init dec)).Adv)
    (c : GraphAgentConf w (soloProgram init dec)) {a b : Fin (soloProgram init dec).agents}
    (hab : a ≠ b) (ha : a ∈ A) (hb : b ∈ A) (heq : (c a).1.1 = (c b).1.1) :
    (stepS w (soloProgram init dec) A adv c b).1 = (c b).1 := by
  classical
  set v := hideDormant w (soloProgram init dec) A (fun j => (c j).1) b
    ((graphAgentSystem w (soloProgram init dec)).look adv (fun j => (c j).1) b) with hv
  have hex : 2 ≤ v.extra := by
    have h1 : v.extra = (@Finset.filter _ (fun x => x ∈ A ∧ @Eq (Fin w.n) (c x).1.1 (c b).1.1)
        (fun _ => Classical.propDecidable _) Finset.univ).card := by
      rw [hv]; unfold hideDormant; rfl
    rw [h1, ← Finset.card_pair hab]
    refine Finset.card_le_card fun x hx => ?_
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    refine (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).2 ?_
    rcases hx with rfl | rfl
    · exact ⟨Finset.mem_univ _, ha, heq⟩
    · exact ⟨Finset.mem_univ _, hb, rfl⟩
  have hc : (soloProgram init dec).compute w.D (c b).2 v =
      (⟨0, (soloProgram init dec).hstates⟩, v.own, .stay) := ite_eq_left hex
  unfold stepS
  simp only [hb, ite_true]
  rw [← hv]
  simp only [GraphAgentProgram.toAlgorithm, GraphAgentProgram.computeFixed, hc]
  rfl

/-- A dormant agent does nothing. -/
theorem stepS_idle {p : GraphAgentProgram} (A : Set (Fin p.agents))
    (adv : (graphAgentSystem w p).Adv) (c : GraphAgentConf w p) (i : Fin p.agents) (hi : i ∉ A) :
    stepS w p A adv c i = c i := by
  unfold stepS
  simp only [hi, ite_false]

/-- The label never changes. -/
theorem stepS_label {p : GraphAgentProgram} (A : Set (Fin p.agents))
    (adv : (graphAgentSystem w p).Adv) (c : GraphAgentConf w p) (i : Fin p.agents) :
    (stepS w p A adv c i).1.2.label = (c i).1.2.label := by
  by_cases hi : i ∈ A
  · unfold stepS
    simp only [hi, ite_true]
    rfl
  · rw [stepS_idle A adv c i hi]

/-- **The run is the two solo runs, each from its own start, until the first common node at which
both agents exist; there they stay.** -/
theorem runS_eq
    (e : Common.RelaxedExecution (graphAgentSystem w (soloProgram init dec))
      ((soloProgram init dec).toAlgorithm w))
    (hfol : ∀ t, e.conf (t + 1) =
      stepS w (soloProgram init dec) (e.sched t) (e.adv t) (e.conf t))
    (wake : Fin (soloProgram init dec).agents → ℕ)
    (hds : ∀ t i, i ∈ e.sched t ↔ wake i ≤ t) (lab : Fin (soloProgram init dec).agents → ℕ)
    (hlab : ∀ i, (e.conf 0 i).1.2.label = some (lab i))
    (s : Fin (soloProgram init dec).agents → Fin w.n)
    (hs : ∀ i, stateAt init dec (e.conf 0) i = (s i, init)) (r0 : ℕ)
    (hw0 : ∀ i, wake i ≤ r0)
    (hr0 : ∀ i j, (solo dec init w.G (lab i) (s i) (r0 - wake i)).1 =
      (solo dec init w.G (lab j) (s j) (r0 - wake j)).1)
    (hmin : ∀ r < r0, ∀ i j, i ≠ j → wake i ≤ r → wake j ≤ r →
      (solo dec init w.G (lab i) (s i) (r - wake i)).1 ≠
        (solo dec init w.G (lab j) (s j) (r - wake j)).1) (t : ℕ) :
    ∀ i, stateAt init dec (e.conf t) i =
      solo dec init w.G (lab i) (s i) (min t r0 - wake i) := by
  have hl : ∀ t i, (e.conf t i).1.2.label = some (lab i) := by
    intro t i
    induction t with
    | zero => exact hlab i
    | succ t ih => rw [hfol, stepS_label, ih]
  induction t with
  | zero => intro i; rw [hs i]; simp [solo]
  | succ t ih =>
    intro i
    have hp : ∀ j, (e.conf t j).1.1 = (solo dec init w.G (lab j) (s j) (min t r0 - wake j)).1 :=
      fun j => congrArg Prod.fst (ih j)
    rw [hfol]
    by_cases ht : t < r0
    · rw [min_eq_left (show t + 1 ≤ r0 by omega)]
      have ihi := ih i
      rw [min_eq_left ht.le] at ihi hp
      by_cases hi : wake i ≤ t
      · rw [stepS_walk init dec _ _ _ i ((hds t i).2 hi) (lab i) (hl t i), ihi,
          show t + 1 - wake i = (t - wake i) + 1 by omega]
        · unfold solo; rw [Function.iterate_succ_apply']
        · intro a ha hq
          by_contra hai
          rw [hp a, hp i] at hq
          exact hmin t ht a i hai ((hds t a).1 ha) hi hq
      · have hid := stepS_idle (e.sched t) (e.adv t) (e.conf t) i (fun h => hi ((hds t i).1 h))
        unfold stateAt at ihi ⊢
        rw [hid, ihi, show t + 1 - wake i = t - wake i by omega]
    · have ihi := ih i
      rw [min_eq_right (show r0 ≤ t by omega)] at ihi hp
      rw [min_eq_right (show r0 ≤ t + 1 by omega), ← ihi]
      obtain ⟨j, hji⟩ : ∃ j : Fin (soloProgram init dec).agents, j ≠ i := by
        let a : Fin (soloProgram init dec).agents := ⟨0, by show 0 < 2; decide⟩
        let b : Fin (soloProgram init dec).agents := ⟨1, by show 1 < 2; decide⟩
        by_cases h : a = i
        · refine ⟨b, fun hb => ?_⟩
          have := congrArg Fin.val (h.trans hb.symm)
          exact absurd this (by show ¬ (0 = 1); decide)
        · exact ⟨a, h⟩
      have hk := stepS_still init dec (e.sched t) (e.adv t) (e.conf t) hji
        ((hds t j).2 (by have := hw0 j; omega)) ((hds t i).2 (by have := hw0 i; omega))
        (by rw [hp j, hp i]; exact hr0 j i)
      unfold stateAt
      rw [hk]

end bridge

/-- The delay of a run is the latest wake-up round. -/
theorem execDelay_eq {w : GraphAgentInstance} {p : GraphAgentProgram}
    (e : Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w))
    (wake : Fin p.agents → ℕ) (hds : ∀ t i, i ∈ e.sched t ↔ wake i ≤ t) :
    execDelay e = Finset.univ.sup wake := by
  classical
  have hsup : ∀ i, ∃ t' ≤ Finset.univ.sup wake, i ∈ e.sched t' := fun i =>
    ⟨wake i, Finset.le_sup (Finset.mem_univ i), (hds _ i).2 le_rfl⟩
  have hex : ∃ t, ∀ i, ∃ t' ≤ t, i ∈ e.sched t' := ⟨_, hsup⟩
  unfold execDelay
  rw [dite_eq_left hex]
  refine le_antisymm (@Nat.find_min' _ (fun _ => Classical.propDecidable _) hex _ hsup) (Finset.sup_le fun i _ => ?_)
  obtain ⟨t', ht', hj⟩ := @Nat.find_spec _ (fun _ => Classical.propDecidable _) hex i
  exact ((hds t' i).1 hj).trans ht'

/-- **The engine bridge.** If the solo runs of the two agents of `w` are at a common node within
`B` rounds of the later start, and not before it, for all start rounds, then the program solves `w`
in the model, in time at most `B`. -/
theorem instance_startup {St : Type} [Denumerable St] (init : St) (dec : Rule St)
    {axes : GraphAgentAxes} (hids : axes.ids = .unique) {w : GraphAgentInstance}
    (hteam : w.team = 2) (hgood : w.goodCount = 2) (B : ℕ)
    (hS : ∀ i j : Fin w.team, i ≠ j → ∀ wA wB : ℕ, ∃ r, max wA wB ≤ r ∧ r ≤ max wA wB + B ∧
      (solo dec init w.G (w.labels i) (w.start i) (r - wA)).1 =
        (solo dec init w.G (w.labels j) (w.start j) (r - wB)).1) :
    taskS (partsOf axes familyGoal) (soloAlgorithm init dec) w ∧
      TimeBoundS (partsOf axes familyGoal) (soloAlgorithm init dec) w hteam.symm B := by
  classical
  let a : Fin (soloProgram init dec).agents := ⟨0, by show 0 < 2; decide⟩
  let b : Fin (soloProgram init dec).agents := ⟨1, by show 1 < 2; decide⟩
  have hab : a ≠ b := fun h => Nat.zero_ne_one (congrArg Fin.val h)
  have h2 : ∀ i, i = a ∨ i = b := fun i => two_agents a b i hab
  have h : (soloProgram init dec).agents = w.team := hteam.symm
  let lab (i : Fin (soloProgram init dec).agents) := w.labels (Fin.cast h i)
  let s (i : Fin (soloProgram init dec).agents) := w.start (Fin.cast h i)
  -- every admitted run
  have hrun (e : GraphAgentExecution (soloAlgorithm init dec) w)
      (hT : IsDelayedFSync e.sched)
      (h0 : e.conf 0 = (partsOf axes familyGoal).initialConf w (soloProgram init dec) h)
      (hok : execOkS (partsOf axes familyGoal) w e) :
      (∃ r, execDelay e ≤ r ∧ r ≤ execDelay e + B ∧ (e.conf r a).1.1 = (e.conf r b).1.1) ∧
        ∀ t i, ∃ j ≤ execDelay e + B, (e.conf t i).1.2.reg =
          Encodable.encode (solo dec init w.G (lab i) (s i) j).2 := by
    obtain ⟨wake, hds⟩ := hT
    have hD : execDelay e = max (wake a) (wake b) := by
      rw [execDelay_eq e wake hds]
      refine le_antisymm (Finset.sup_le fun i _ => ?_)
        (max_le (Finset.le_sup (Finset.mem_univ a)) (Finset.le_sup (Finset.mem_univ b)))
      rcases h2 i with rfl | rfl
      · exact le_max_left _ _
      · exact le_max_right _ _
    obtain ⟨r, hr1, hr2, hr3⟩ := hS (Fin.cast h a) (Fin.cast h b)
      (fun he => hab (Fin.cast_injective h he)) (wake a) (wake b)
    have hex : ∃ r, max (wake a) (wake b) ≤ r ∧
        (solo dec init w.G (lab a) (s a) (r - wake a)).1 =
          (solo dec init w.G (lab b) (s b) (r - wake b)).1 := ⟨r, hr1, hr3⟩
    set r0 := Nat.find hex with hr0
    obtain ⟨hs1, hs2⟩ := Nat.find_spec hex
    rw [← hr0] at hs1 hs2
    have hle : r0 ≤ r := Nat.find_min' hex ⟨hr1, hr3⟩
    have hlabel : ∀ i, (e.conf 0 i).1.2.label = some (lab i) := by
      intro i
      rw [h0]
      show (idsOf axes.ids).visible w (Fin.cast h i) = _
      rw [hids]
      rfl
    have hinit : ∀ i, stateAt init dec (e.conf 0) i = (s i, init) := by
      intro i
      rw [h0]
      change (s i, Denumerable.ofNat St (Encodable.encode init)) = (s i, init)
      rw [Denumerable.ofNat_encode]
    have hR := runS_eq init dec e hok.1 wake hds lab hlabel s hinit r0
      (fun i => by
        rcases h2 i with rfl | rfl
        · exact (le_max_left _ _).trans hs1
        · exact (le_max_right _ _).trans hs1)
      (fun i j => by
        rcases h2 i with rfl | rfl <;> rcases h2 j with rfl | rfl
        · rfl
        · exact hs2
        · exact hs2.symm
        · rfl)
      (fun r' hr' i j hij hi hj he => by
        rcases h2 i with rfl | rfl <;> rcases h2 j with rfl | rfl
        · exact hij rfl
        · exact Nat.find_min hex hr' ⟨max_le hi hj, he⟩
        · exact Nat.find_min hex hr' ⟨max_le hj hi, he.symm⟩
        · exact hij rfl)
    refine ⟨⟨r0, by omega, by omega, ?_⟩, fun t i => ⟨min t r0 - wake i, ?_, ?_⟩⟩
    · have h3 := congrArg Prod.fst (hR r0 a)
      have h4 := congrArg Prod.fst (hR r0 b)
      rw [min_self] at h3 h4
      exact h3.trans (hs2.trans h4.symm)
    · have := min_le_right t r0
      omega
    · rw [← hR t i]
      exact (Denumerable.encode_ofNat _).symm
  have hread : ∀ {e : GraphAgentExecution (soloAlgorithm init dec) w} {r : ℕ},
      (e.conf r a).1.1 = (e.conf r b).1.1 → (partsOf axes familyGoal).holdsAt e r := by
    intro e r hm
    refine ⟨a, b, ?_, ?_, hab, hm⟩
    · simp only [goodTeamOf]; rw [hgood]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, a.isLt⟩
    · simp only [goodTeamOf]; rw [hgood]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, b.isLt⟩
  refine ⟨⟨h, ⟨fun _ => soloProgram_silent init dec, fun τ => ?_⟩,
    fun he => absurd he (show ¬ (goalOf familyGoal).isExploration by decide), fun _ => hteam,
    fun h' e hT h0 hok => ?_⟩, fun e hT h0 hok => ?_⟩
  · let bits (i : Fin (soloProgram init dec).agents) (j : ℕ) :=
      Nat.size (Encodable.encode (solo dec init w.G (lab i) (s i) j).2)
    let maxima (i : Fin (soloProgram init dec).agents) := (Finset.range (τ + B + 1)).sup (bits i)
    refine ⟨Finset.univ.sup maxima, ?_⟩
    rintro _ ⟨reg, ⟨h', e, t, i, hT, hd, h0, hok, rfl⟩, rfl⟩
    obtain ⟨j, hj, hjr⟩ := (hrun e hT h0 hok).2 t i
    show Nat.size (e.conf t i).1.2.reg ≤ _
    rw [hjr]
    exact (Finset.le_sup (f := bits i) (Finset.mem_range.2 (by omega))).trans
      (Finset.le_sup (f := maxima) (Finset.mem_univ i))
  · obtain ⟨r, hr1, -, hm⟩ := (hrun e hT h0 hok).1
    exact ⟨r, hr1, a, b, hab, hm⟩
  · obtain ⟨r, hr1, hr2, hm⟩ := (hrun e hT h0 hok).1
    exact ⟨r, hr2, hr1, hread hm⟩

/-! ## Runs exist, and the task is not trivial -/

/-- The run of the program with the given start rounds, on empty whiteboards. -/
def runS (X : Parts) (w : GraphAgentInstance) (p : GraphAgentProgram) (h : p.agents = w.team)
    (wake : Fin p.agents → ℕ) : Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w) where
  conf := fun t => Nat.rec (X.initialConf w p h)
    (fun t c => stepS w p {i | wake i ≤ t} ⟨fun _ => 0, ()⟩ c) t
  sched := fun t => {i | wake i ≤ t}
  adv := fun _ => ⟨fun _ => 0, ()⟩

theorem runS_ok (X : Parts) (w : GraphAgentInstance) (p : GraphAgentProgram)
    (h : p.agents = w.team) (wake : Fin p.agents → ℕ) :
    IsDelayedFSync (runS X w p h wake).sched ∧ (runS X w p h wake).conf 0 = X.initialConf w p h ∧
      execOkS X w (runS X w p h wake) :=
  ⟨⟨wake, fun _ _ => Iff.rfl⟩, rfl, fun _ => rfl, fun _ _ _ => rfl⟩

/-- The rule that never moves. -/
def idleRule : Rule ℕ := fun _ _ _ _ x => (x, .stay)

/-- **A failing algorithm**: agents that never move do not meet from two different nodes. -/
theorem idle_not_taskS (X : Parts) (w : GraphAgentInstance)
    (hw : ∀ i j : Fin w.team, i ≠ j → w.start i ≠ w.start j) :
    ¬ taskS X (soloAlgorithm 0 idleRule) w := by
  classical
  rintro ⟨h, -, -, -, hall⟩
  obtain ⟨h1, h2, h3⟩ := runS_ok X w (soloProgram 0 idleRule) h (fun _ => 0)
  obtain ⟨r, -, i, j, hij, hm⟩ := hall h (runS X w (soloProgram 0 idleRule) h fun _ => 0) h1 h2 h3
  have hstay : ∀ (A : Set (Fin (soloProgram 0 idleRule).agents))
      (adv : (graphAgentSystem w (soloProgram 0 idleRule)).Adv)
      (c : GraphAgentConf w (soloProgram 0 idleRule)) k,
      (stepS w (soloProgram 0 idleRule) A adv c k).1.1 = (c k).1.1 := by
    intro A adv c k
    by_cases hk : k ∈ A
    · have hc : ∀ v, ((soloProgram 0 idleRule).compute w.D (c k).2 v).2.2 = .stay := by
        intro v
        by_cases h2 : 2 ≤ v.extra
        · exact congrArg (fun x => x.2.2) (show (soloProgram 0 idleRule).compute w.D (c k).2 v = _
            from ite_eq_left h2)
        · exact congrArg (fun x => x.2.2) (show (soloProgram 0 idleRule).compute w.D (c k).2 v = _
            from ite_eq_right h2)
      unfold stepS
      simp only [hk, ite_true]
      simp only [GraphAgentProgram.toAlgorithm, GraphAgentProgram.computeFixed, hc]
      rfl
    · rw [stepS_idle A adv c k hk]
  have hpos : ∀ t k, ((runS X w (soloProgram 0 idleRule) h fun _ => 0).conf t k).1.1 =
      w.start (Fin.cast h k) := by
    intro t k
    induction t with
    | zero => rfl
    | succ t ih => exact (hstay _ _ _ k).trans ih
  exact hw _ _ (fun he => hij (Fin.cast_injective h he)) (by rw [← hpos r i, ← hpos r j]; exact hm)

end

end MobilityMatters.Survey.Rendezvous.Shared.Startup
