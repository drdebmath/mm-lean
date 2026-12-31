module

public import MobilityMatters.Survey.BfsAgents.Dispersed.Abstract
public import MobilityMatters.Survey.BfsAgents.Models.Assumptions.Dispersed
public import MobilityMatters.Formalization.Claims.BfsAgents.Dispersed
public import MobilityMatters.Assemble.GraphAgents.ComposeFacts
public import MobilityMatters.Graphs.PortGraphMask

@[expose] public section

/-!
# bfs-agents / dispersed: the engine bridge (subtask of hub task 398)

Any rule meeting `AbsSpec` proves the generated row over `model_dispersed`.

The program of a rule (`bridgeProgram step out`, a `GraphUniformProgram`): one control state, one
data value, an empty port register (`entry = none`), and the record of the rule in its register
(initially `0`).  Its Compute reads the degree of the node, the arrival ports
(`arr q = (arrival q).val` for `q < D`, else `0`), the agent's own label (`getD 0`), its own
register and the multiset of the labels and registers of the co-located agents, applies `step`,
writes the new record into the register, and leaves by the chosen port `q` only when `q < D` and
`q < degree` (it stays otherwise).  Its output is `out degree label register` in the `bfs` field.
Pattern: `Survey/Dispersion/TreeRootedLogN/{Program,Engine}.lean`,
`Survey/SubgraphCountingAgents/TriangleBridge.lean`.

| source | Lean name | status |
|---|---|---|
| engine run = abstract run (synchronous, no faults, dispersed start, unique visible labels) | `engine_inv` | PROVED |
| the goal `bfsAgentsHoldsAt` from the round `T` of `AbsSpec` | `holds_of_spec`, `time_bound`, `solves` | PROVED |
| time `≤ C · timeBound + C` | `time_le` | PROVED |
| memory: one used control value, register `≤ C log₂ n + C`, label charge `≤ 2 log₂ n + 2` | `bits_le` | PROVED |
| the row from `AbsSpec` | `row_of_absSpec` | PROVED |
-/

namespace MobilityMatters.Survey.BfsAgents.DispersedAbs


open MobilityMatters.Formalization MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.Compose MobilityMatters.Survey.BfsAgents.Models in
/-- The value of a label (labels are `some ℓ` under unique identifiers). -/
def lab (o : Option ℕ) : ℕ := o.getD 0

open MobilityMatters.Formalization MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.Compose MobilityMatters.Survey.BfsAgents.Models in
/-- The engine action of a port choice at a node of degree `deg`: leave by `q` when `q < D` and
`q < deg`, stay otherwise. -/
def actOf (D deg : ℕ) (o : Option ℕ) : AgentAct (Fin D) :=
  match o with
  | some q => if h : q < D ∧ q < deg then .leave ⟨q, h.1⟩ else .stay
  | none => .stay

open MobilityMatters.Formalization MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.Compose MobilityMatters.Survey.BfsAgents.Models in
/-- **The program of a rule**: one state, one data value, an empty port register; the record of
the rule in the register; the output `out` of the degree, the label and the record. -/
def bridgeProgram (step : Step) (out : Out) : GraphUniformProgram where
  states := 1
  hstates := le_rfl
  dataStates := 1
  hdata := le_rfl
  usesReg := true
  init := 0
  initLight := fun _ => ⟨⟨none, 0⟩, none, (0 : ℕ)⟩
  compute := fun D s v =>
    let o := step v.degree (fun q => if h : q < D then (v.arrival ⟨q, h⟩).val else 0)
      (lab v.own.label) v.own.reg (v.others.map (fun m => (lab m.label, m.reg)))
    (s, ⟨⟨none, 0⟩, v.own.label, o.1⟩, actOf D v.degree o.2)
  output := fun _ => ⟨fun _ v => ⟨out v.degree (lab v.own.label) v.own.reg, none, none, none⟩⟩

open MobilityMatters.Formalization MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.Compose MobilityMatters.Survey.BfsAgents.Models in
/-- The uniform algorithm of `model_dispersed` (communication local: no silence guard). -/
def bridgeAlg (step : Step) (out : Out) : parts_dispersed.UniformAlgo :=
  ⟨bridgeProgram step out,
    fun hc => (Assumptions.Model.Communication.Local.isNone_iff.mp hc).elim⟩

/-! ### The engine run is the abstract run -/

open MobilityMatters.Formalization MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.Compose MobilityMatters.Survey.BfsAgents.Models in
/-- The engine's move of an agent: through the port it leaves by, or nowhere. -/
theorem sys_move (w : GraphAgentInstance) (p : GraphAgentProgram)
    (env : (graphAgentSystem w p).Adv)
    (c : Fin p.agents → (graphAgentSystem w p).Pos × (graphAgentSystem w p).Light)
    (i : Fin p.agents) (act : AgentAct (Fin w.D)) :
    (graphAgentSystem w p).move env c i act =
      (match act with
        | .leave q => if q.val < w.G.degree (c i).1 then w.G.nbr (c i).1 q else (c i).1
        | _ => (c i).1) := by
  cases act <;> rfl

open MobilityMatters.Formalization MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.Compose MobilityMatters.Survey.BfsAgents.Models in
/-- The `others` entry of the look of agent `i` in configuration `c` under environment `env` is `some m` exactly when `a ≠ i`, `a` is at the same position as `i`, and `a`'s light is `m`. The `env` and `p` are part of the system, not of the condition. -/
theorem look_others_some (w : GraphAgentInstance) (p : GraphAgentProgram)
    (env : (graphAgentSystem w p).Adv)
    (c : Fin p.agents → (graphAgentSystem w p).Pos × (graphAgentSystem w p).Light)
    (i a : Fin p.agents) (m : (graphAgentSystem w p).Light) :
    ((graphAgentSystem w p).look env c i).others a = some m ↔
      a ≠ i ∧ (c a).1 = (c i).1 ∧ (c a).2 = m := by
  unfold graphAgentSystem labelledAgentSystem
  dsimp only
  split_ifs with h1 h2 <;> simp_all
  exact Option.some_inj

open MobilityMatters.Formalization MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.Compose MobilityMatters.Survey.BfsAgents.Models in
/-- A `filterMap` whose function is `some ∘ L` on a predicate and `none` off it. -/
theorem filterMap_eq' {α β : Type*} (g : α → Option β) (P : α → Prop) [DecidablePred P]
    (L : α → β) (hg : ∀ a, P a → g a = some (L a)) (hn : ∀ a, ¬ P a → g a = none)
    (s : Multiset α) : s.filterMap g = (s.filter P).map L := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    by_cases hp : P a
    · simp [Multiset.filterMap_cons_some _ _ _ (hg a hp), Multiset.filter_cons_of_pos _ hp, ih]
    · simp [Multiset.filterMap_cons_none _ _ (hn a hp), Multiset.filter_cons_of_neg _ hp, ih]

open MobilityMatters.Formalization MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.Compose MobilityMatters.Survey.BfsAgents.Models in
/-- Reindexing a filtered map over `Finset.univ` by an equivalence. -/
theorem reindex' {α β γ : Type*} [Fintype α] [Fintype β] (σ : α ≃ β) (p : β → Prop)
    [DecidablePred p] (g : β → γ) :
    (Finset.univ.filter (fun a => p (σ a))).val.map (fun a => g (σ a)) =
      (Finset.univ.filter p).val.map g := by
  rw [← Finset.map_univ_equiv σ, Finset.filter_map, Finset.map_val, Multiset.map_map]
  rfl

open MobilityMatters.Formalization MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.Compose MobilityMatters.Survey.BfsAgents.Models in
/-- The output of `step` on a uniform view of the program. -/
def bStep (step : Step) (out : Out) (D : ℕ)
    (v : GraphUniformView ((bridgeProgram step out).Mem D) (Fin D) ℕ ℕ) : ℕ × Option ℕ :=
  step v.degree (fun q => if h : q < D then (v.arrival ⟨q, h⟩).val else 0)
    (lab v.own.label) v.own.reg (v.others.map (fun m => (lab m.label, m.reg)))

open MobilityMatters.Formalization MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.Compose MobilityMatters.Survey.BfsAgents.Models in
/-- The node an agent at `x` reaches with the port choice `o` (as in `absNext`). -/
def posNext (w : GraphAgentInstance) (x : Fin w.n) (o : Option ℕ) : Fin w.n :=
  match o with
  | some q => if h : q < w.D ∧ q < w.G.degree x then w.G.nbr x ⟨q, h.1⟩ else x
  | none => x

open MobilityMatters.Formalization MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.Compose MobilityMatters.Survey.BfsAgents.Models in
/-- Interpreting the action `actOf w.D (w.G.degree x) o` as a position change at node `x` gives `posNext w x o`: a `some q` choice moves to `w.G.nbr x q` only when `q < w.D` and `q < w.G.degree x`, and otherwise the agent stays at `x`, as does `none`. -/
theorem move_act (w : GraphAgentInstance) (x : Fin w.n) (o : Option ℕ) :
    (match actOf w.D (w.G.degree x) o with
      | AgentAct.leave q => if q.val < w.G.degree x then w.G.nbr x q else x
      | _ => x) = posNext w x o := by
  rcases o with _ | q
  · rfl
  · by_cases hq : q < w.D ∧ q < w.G.degree x
    · simp [hq, actOf, posNext]
    · simp [hq, actOf, posNext]

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents in
/-- The port graph of `w` with the arrival ports the engine shows: `rev v q` at a port `q` of `v`,
and `q` itself at a port `v` does not have (engine fix of hub task #2389: the engine no longer reads
`rev` off the graph there).  Same nodes, degrees and neighbours as `w.G`. -/
def maskG (w : GraphAgentInstance) : PortGraph (Fin w.n) w.D where
  degree := w.G.degree
  degree_le := w.G.degree_le
  nbr := w.G.nbr
  nbr_inj := w.G.nbr_inj
  rev := fun v q => if q.val < w.G.degree v then w.G.rev v q else q
  rev_valid := fun v p hp => by simp only [hp, ↓reduceIte]; exact w.G.rev_valid v p hp
  rev_spec := fun v p hp => by simp only [hp, ↓reduceIte]; exact w.G.rev_spec v p hp

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents in
/-- The arrival ports of `maskG w` are those of the library's masked graph `PortGraph.mask`. -/
theorem maskG_rev (w : GraphAgentInstance) : (maskG w).rev = w.G.mask.rev := rfl

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents in
/-- At a valid port `maskG w` and `PortGraph.mask` lead to the same neighbour. -/
theorem maskG_nbr (w : GraphAgentInstance) (v : Fin w.n) (p : Fin w.D)
    (hp : p.val < w.G.degree v) : (maskG w).nbr v p = w.G.mask.nbr v p :=
  (PortGraph.mask_nbr w.G v p hp).symm

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents in
/-- The instance `w` with the port graph `maskG w`: it differs from `w` only in the arrival ports
at ports a node does not have, which no goal or well-formedness condition reads.  The abstract run
on it is the run the engine executes on `w`. -/
def maskInst (w : GraphAgentInstance) : GraphAgentInstance :=
  { w with G := maskG w, compat := w.compat }

open MobilityMatters.Formalization MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.Compose MobilityMatters.Survey.BfsAgents.Models in
/-- The executions of the program run by the team of `w`. -/
abbrev Exec (step : Step) (out : Out) (w : GraphAgentInstance) : Type :=
  Common.RelaxedExecution (graphAgentSystem w ((bridgeProgram step out).runProgram w.team))
    (((bridgeProgram step out).runProgram w.team).toAlgorithm w)

open MobilityMatters.Formalization MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.Compose MobilityMatters.Survey.BfsAgents.Models in
/-- The uniform view of agent `i` in round `t` of an engine run. -/
noncomputable def bView {step : Step} {out : Out} {w : GraphAgentInstance} (e : Exec step out w)
    (t : ℕ) (i : Fin ((bridgeProgram step out).runProgram w.team).agents) :
    GraphUniformView ((bridgeProgram step out).Mem w.D) (Fin w.D) ℕ ℕ :=
  collapseView ((graphAgentSystem w ((bridgeProgram step out).runProgram w.team)).look (e.adv t)
    (fun j => (e.conf t j).1) i)

open MobilityMatters.Formalization MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.Compose MobilityMatters.Survey.BfsAgents.Models in
/-- **One engine round** of an active agent that follows the program. -/
theorem engine_step {step : Step} {out : Out} {w : GraphAgentInstance} (e : Exec step out w)
    (t : ℕ) (i : Fin ((bridgeProgram step out).runProgram w.team).agents) (hf : e.FollowsStep t i)
    (ha : i ∈ e.sched t) :
    (e.conf (t + 1) i).1.1 = posNext w (e.conf t i).1.1 (bStep step out w.D (bView e t i)).2 ∧
      ((e.conf (t + 1) i).1.2.reg : ℕ) = (bStep step out w.D (bView e t i)).1 ∧
      (e.conf (t + 1) i).1.2.label = (e.conf t i).1.2.label ∧
      (e.conf (t + 1) i).1.2.mem.entry = none := by
  unfold Common.RelaxedExecution.FollowsStep at hf
  rw [hf, Common.step]
  simp only [ha, ↓reduceIte, GraphAgentProgram.toAlgorithm, GraphAgentProgram.computeFixed,
    sys_move]
  refine ⟨?_, rfl, rfl, rfl⟩
  exact move_act w _ _

open MobilityMatters.Formalization MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.Compose MobilityMatters.Survey.BfsAgents.Models in
/-- **The induction**: position, register, label and port register of every agent agree with
the abstract run in every round. -/
theorem engine_inv {step : Step} {out : Out} (w : GraphAgentInstance)
    (h : ((bridgeProgram step out).runProgram w.team).agents = w.team)
    (e : Exec step out w)
    (htime : parts_dispersed.timing.predicate e.sched)
    (h0 : e.conf 0 = parts_dispersed.initialConf w ((bridgeProgram step out).runProgram w.team) h)
    (hok : parts_dispersed.execOk axes_dispersed w h e)
    (t : ℕ) (i : Fin ((bridgeProgram step out).runProgram w.team).agents) :
    (e.conf t i).1.1 = (absRun step (maskInst w) t (Fin.cast h i)).1 ∧
      ((e.conf t i).1.2.reg : ℕ) = (absRun step (maskInst w) t (Fin.cast h i)).2 ∧
      (e.conf t i).1.2.label = some (w.labels (Fin.cast h i)) ∧
      (e.conf t i).1.2.mem.entry = none := by
  have hnf : Common.NoFaults e :=
    execOk_noFaults (axes := axes_dispersed) (goal := familyGoal) rfl hok
  induction t generalizing i with
  | zero =>
    rw [h0]
    exact ⟨rfl, rfl, rfl, rfl⟩
  | succ t ih =>
    have ha : i ∈ e.sched t := by rw [show e.sched t = Set.univ from htime t]; trivial
    obtain ⟨hp, hr, hl, hent⟩ := engine_step e t i (hnf t i) ha
    obtain ⟨hp0, hr0, hl0, -⟩ := ih i
    have hO : (bView e t i).others.map (fun m => (lab m.label, (m.reg : ℕ))) =
        absObs w (absRun step (maskInst w) t) (Fin.cast h i) := by
      classical
      unfold bView collapseView
      dsimp only
      rw [Multiset.filterMap_map]
      erw [filterMap_eq' _ (fun a => a ≠ i ∧ (e.conf t a).1.1 = (e.conf t i).1.1)
        (fun a => (e.conf t a).1.2)]
      · erw [Multiset.map_map]
        unfold absObs
        rw [← reindex' (finCongr h), Finset.filter_val]
        have hfun : ((fun m : ((bridgeProgram step out).runProgram w.team).Mem w.D =>
            (lab m.label, (m.reg : ℕ))) ∘ fun a => (e.conf t a).1.2) =
            fun a => (w.labels ((finCongr h) a), (absRun step (maskInst w) t ((finCongr h) a)).2) := by
          funext a
          simp only [Function.comp, finCongr_apply]
          rw [(ih a).2.2.1, (ih a).2.1]
          rfl
        erw [hfun]
        congr 1
        apply Multiset.filter_congr
        intro a _
        rw [(ih a).1, hp0, finCongr_apply]
        exact and_congr (not_congr (Fin.cast_inj h).symm) Iff.rfl
      · intro a ha
        exact (look_others_some w _ (e.adv t) (fun j => (e.conf t j).1) i a _).2
          ⟨ha.1, ha.2, rfl⟩
      · intro a ha
        simp only [Function.comp, id]
        rcases hx : ((graphAgentSystem w ((bridgeProgram step out).runProgram w.team)).look
          (e.adv t) (fun j => (e.conf t j).1) i).others a with _ | m
        · rfl
        · obtain ⟨h1, h2, -⟩ := (look_others_some w _ _ _ i a m).1 hx
          exact absurd ⟨h1, h2⟩ ha
    have hout : bStep step out w.D (bView e t i) = step (w.G.degree (absRun step (maskInst w) t (Fin.cast h i)).1)
        (fun q => if hq : q < w.D then
          ((maskG w).rev (absRun step (maskInst w) t (Fin.cast h i)).1 ⟨q, hq⟩).val else 0)
        (w.labels (Fin.cast h i)) (absRun step (maskInst w) t (Fin.cast h i)).2
        (absObs w (absRun step (maskInst w) t) (Fin.cast h i)) := by
      unfold bStep
      rw [hO]
      change step (w.G.degree (e.conf t i).1.1)
        (fun q => if hq : q < w.D then ((maskG w).rev (e.conf t i).1.1 ⟨q, hq⟩).val else 0)
        (lab (e.conf t i).1.2.label) ((e.conf t i).1.2.reg : ℕ) _ = _
      rw [hp0, hr0, hl0]
      rfl
    refine ⟨?_, ?_, ?_, hent⟩
    · rw [hp, hp0, hout]
      rfl
    · rw [hr, hout]
      rfl
    · rw [hl, hl0]

/-! ### The goal, the time and the memory -/

open MobilityMatters.Formalization MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.Compose MobilityMatters.Survey.BfsAgents.Models in
/-- `BfsPortsAt` along a cast of the agents' index type. -/
theorem bfsPorts_cast (w : GraphAgentInstance) {k k' : ℕ} (h : k = k') (pos : Fin k' → Fin w.n)
    (o : Fin k' → Option MobilityMatters.Assemble.GraphAgents.BFSOutput) (r : Fin w.n) (parent : Fin w.n → Option (Fin w.n))
    (hb : BfsPortsAt w pos o r parent) :
    BfsPortsAt w (fun i : Fin k => pos (Fin.cast h i)) (fun i => o (Fin.cast h i)) r parent := by
  subst h
  exact hb

open MobilityMatters.Formalization MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.Compose MobilityMatters.Survey.BfsAgents.Models in
/-- The BFS output of an agent of the engine run. -/
theorem output_bfs {step : Step} {out : Out} {w : GraphAgentInstance}
    (e : GraphAgentExecution ((bridgeProgram step out).runAlgorithm w.team) w) (t : ℕ)
    (i : Fin ((bridgeProgram step out).runProgram w.team).agents) :
    (algorithmOutput e t i).bfs =
      out (w.G.degree (e.conf t i).1.1) (lab (e.conf t i).1.2.label) ((e.conf t i).1.2.reg : ℕ) :=
  rfl

open MobilityMatters.Formalization MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.Compose MobilityMatters.Survey.BfsAgents.Models in
/-- **The goal from the abstract run**: a BFS tree known by ports on the abstract run from round
`T` on is known by ports on the engine run from round `T` on. -/
theorem holds_of_spec {step : Step} {out : Out} (w : GraphAgentInstance)
    (h : ((bridgeProgram step out).runProgram w.team).agents = w.team)
    (e : GraphAgentExecution ((bridgeProgram step out).runAlgorithm w.team) w)
    (htime : parts_dispersed.timing.predicate e.sched)
    (h0 : e.conf 0 = parts_dispersed.initialConf w ((bridgeProgram step out).runProgram w.team) h)
    (hok : parts_dispersed.execOk axes_dispersed w h e) (T : ℕ) (r : Fin w.n)
    (parent : Fin w.n → Option (Fin w.n)) (hT : Specs.IsBFSTree w.H r parent)
    (hP : ∀ t ≥ T, BfsPortsAt w (fun i => (absRun step (maskInst w) t i).1) (absOut step out (maskInst w) t) r parent) :
    bfsAgentsHoldsAt e T := by
  refine ⟨r, parent, hT, fun t' ht' => ?_⟩
  have hpos : agentPosition e t' = fun i => (absRun step (maskInst w) t' (Fin.cast h i)).1 :=
    funext fun i => (engine_inv w h e htime h0 hok t' i).1
  have hout : (fun i => (algorithmOutput e t' i).bfs) =
      fun i => absOut step out (maskInst w) t' (Fin.cast h i) := by
    funext i
    obtain ⟨h1, h2, h3, -⟩ := engine_inv w h e htime h0 hok t' i
    change out (w.G.degree (e.conf t' i).1.1) (lab (e.conf t' i).1.2.label)
      ((e.conf t' i).1.2.reg : ℕ) = _
    rw [h1, h2, h3]
    rfl
  rw [hpos, hout]
  exact bfsPorts_cast w h _ _ r parent (hP t' ht')

open MobilityMatters.Formalization MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.Compose MobilityMatters.Survey.BfsAgents.Models in
/-- If the rule meets `AbsSpec step out C` and `w` is well formed for `parts_dispersed` with `w.team = w.n`, then every execution of `bridgeProgram step out` on `w` that starts from the dispersed initial configuration and follows the timing predicate and `execOk` reaches the goal `bfsAgentsHoldsAt` by round `C * timeBound w + C`, as stated by `parts_dispersed.TimeBound`. The agent-count hypothesis `h` identifies the program's agent type with `w.team`. -/
theorem time_bound {step : Step} {out : Out} {C : ℕ} (hC : AbsSpec step out C)
    {w : GraphAgentInstance} (hw : parts_dispersed.instanceOk axes_dispersed w)
    (hkn : w.team = w.n) (h : ((bridgeProgram step out).runProgram w.team).agents = w.team) :
    parts_dispersed.TimeBound axes_dispersed ((bridgeProgram step out).runAlgorithm w.team) w h
      (C * timeBound w + C) := by
  intro e htime h0 hok
  obtain ⟨⟨T, hT, r, parent, hbfs, hP⟩, -⟩ := hC (maskInst w) ⟨hw, hkn⟩
  exact ⟨T, hT.trans (Nat.le_add_left _ _), holds_of_spec w h e htime h0 hok T r parent hbfs hP⟩

open MobilityMatters.Formalization MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.Compose MobilityMatters.Survey.BfsAgents.Models in
/-- If the rule meets `AbsSpec step out C` and `w` is well formed for `parts_dispersed` with `w.team = w.n`, then the program's register is bounded on `w` and its `parts_dispersed.registerBits` is at most `C * Nat.log2 w.n + C`, the record-size part of `AbsSpec`, read through `engine_inv`. -/
theorem reg_bound {step : Step} {out : Out} {C : ℕ} (hC : AbsSpec step out C)
    {w : GraphAgentInstance} (hw : parts_dispersed.instanceOk axes_dispersed w)
    (hkn : w.team = w.n) :
    parts_dispersed.RegBoundedOn axes_dispersed w ((bridgeProgram step out).runProgram w.team) ∧
      parts_dispersed.registerBits axes_dispersed w
        ((bridgeProgram step out).runProgram w.team) ≤ C * Nat.log2 w.n + C := by
  have hb : ∀ z ∈ ((bridgeProgram step out).runProgram w.team).regBits ''
      parts_dispersed.usedRegs axes_dispersed w ((bridgeProgram step out).runProgram w.team),
      z ≤ C * Nat.log2 w.n + C := by
    rintro _ ⟨r, ⟨h, e, t, i, htime, h0, hok, -, -, hr⟩, rfl⟩
    change Nat.size r ≤ _
    rw [← hr, (engine_inv w h e htime h0 hok t i).2.1]
    exact (hC (maskInst w) ⟨hw, hkn⟩).2 t _
  exact ⟨⟨_, hb⟩, csSup_le' hb⟩

open MobilityMatters.Formalization MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.Compose MobilityMatters.Survey.BfsAgents.Models in
/-- If the rule meets `AbsSpec step out C` and `w` is well formed for `parts_dispersed` with `w.team = w.n`, then `bridgeAlg step out` solves `model_dispersed` on `w`: it is admitted with the right agent count, its register is bounded, and every admitted execution reaches the goal by the round given in `time_bound`. -/
theorem solves {step : Step} {out : Out} {C : ℕ} (hC : AbsSpec step out C)
    {w : GraphAgentInstance} (hw : parts_dispersed.instanceOk axes_dispersed w)
    (hkn : w.team = w.n) :
    model_dispersed.Solves (bridgeAlg step out) w := by
  have hag : ((bridgeProgram step out).runProgram w.team).agents = w.team :=
    Nat.max_eq_right w.hteam
  change parts_dispersed.graphTask axes_dispersed
    ((bridgeProgram step out).runAlgorithm w.team) w _
  refine ⟨hag, ⟨runProgram_silent _ (bridgeAlg step out).2 w.team, (reg_bound hC hw hkn).1⟩,
    fun h => ((by decide : GraphAgentFamily.bfsAgents ≠ .exploration) h).elim,
    fun h => ((by decide : GraphAgentFamily.bfsAgents ≠ .rendezvous) h).elim, ?_⟩
  intro h e htime h0 hok
  obtain ⟨r, -, hr⟩ := time_bound hC hw hkn h e htime h0 hok
  exact ⟨r, hr⟩

open MobilityMatters.Formalization MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.Compose MobilityMatters.Survey.BfsAgents.Models in
/-- If the rule meets `AbsSpec step out C` and `w` is well formed for `parts_dispersed` with `w.team = w.n`, then the model's least time of `bridgeAlg step out` on `w` is at most `C * timeBound w + C` and the model's time is bounded on `w`, both read off `time_bound`. -/
theorem time_le {step : Step} {out : Out} {C : ℕ} (hC : AbsSpec step out C)
    {w : GraphAgentInstance} (hw : parts_dispersed.instanceOk axes_dispersed w)
    (hkn : w.team = w.n) :
    model_dispersed.time (bridgeAlg step out) w ≤ C * timeBound w + C ∧
      model_dispersed.timeBounded (bridgeAlg step out) w := by
  have hag : ((bridgeProgram step out).runProgram w.team).agents = w.team :=
    Nat.max_eq_right w.hteam
  have hTB := time_bound hC hw hkn hag
  exact ⟨leastTime_le hag _ hTB, ⟨hag, _, hTB⟩⟩

open MobilityMatters.Formalization MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.Compose MobilityMatters.Survey.BfsAgents.Models in
/-- One used memory value: one state, one data value, and the port register always empty. -/
theorem usedMemory_card_le {step : Step} {out : Out} (w : GraphAgentInstance) :
    (parts_dispersed.usedMemory axes_dispersed w
      ((bridgeProgram step out).runProgram w.team)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  have key : ∀ x ∈ parts_dispersed.usedMemory axes_dispersed w
      ((bridgeProgram step out).runProgram w.team), x.2.2 = none := by
    intro x hx
    simp only [Parts.usedMemory, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨h, e, t, i, htime, h0, hok, -, hx⟩ := hx
    rw [← hx]
    exact (engine_inv w h e htime h0 hok t i).2.2.2
  intro a ha b hb
  have h1 : a.1.val < 1 := a.1.isLt
  have h2 : b.1.val < 1 := b.1.isLt
  have h3 : a.2.1.val < 1 := a.2.1.isLt
  have h4 : b.2.1.val < 1 := b.2.1.isLt
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega))
    ((key a ha).trans (key b hb).symm))

open MobilityMatters.Formalization MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.Compose MobilityMatters.Survey.BfsAgents.Models in
/-- For an instance `w` well formed for `parts_dispersed`, the label bound `w.labelBound` is at most `w.team ^ 2`, extracted from the instance-ok hypotheses. -/
theorem labelBound_le {w : GraphAgentInstance}
    (hw : parts_dispersed.instanceOk axes_dispersed w) : w.labelBound ≤ w.team ^ 2 :=
  hw.2.2.2.2.2.2.2.2.2.2.2

open MobilityMatters.Formalization MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.Compose MobilityMatters.Survey.BfsAgents.Models in
/-- If `w` is well formed for `parts_dispersed` and `w.team = w.n`, then the label charge `labelCharge' axes_dispersed.labelSpace w` is at most `2 * Nat.log2 w.n + 2`, using `labelBound_le` and `Nat.clog_le_of_le_pow`. -/
theorem label_bits_le {w : GraphAgentInstance} (hw : parts_dispersed.instanceOk axes_dispersed w)
    (hkn : w.team = w.n) : labelCharge' axes_dispersed.labelSpace w ≤ 2 * Nat.log2 w.n + 2 := by
  change Nat.clog 2 (w.team + w.labelBound) ≤ _
  apply Nat.clog_le_of_le_pow
  have hb := labelBound_le hw
  rw [hkn] at hb ⊢
  have hn : w.n + 1 ≤ 2 ^ (Nat.log2 w.n + 1) := Nat.lt_log2_self
  rw [show 2 * Nat.log2 w.n + 2 = (Nat.log2 w.n + 1) * 2 by omega, pow_mul]
  calc
    w.n + w.labelBound ≤ w.n * (w.n + 1) := by rw [Nat.mul_add, Nat.mul_one, pow_two] at *; omega
    _ ≤ (2 ^ (Nat.log2 w.n + 1)) ^ 2 := by
      rw [pow_two]
      exact Nat.mul_le_mul (by omega) hn

open MobilityMatters.Formalization MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.Compose MobilityMatters.Survey.BfsAgents.Models in
/-- If the rule meets `AbsSpec step out C` and `w` is well formed for `parts_dispersed` with `w.team = w.n`, then the model's memory charge `model_dispersed.bits (bridgeAlg step out) w` is at most `(C + 2) * Nat.log2 w.n + (C + 2)`: the used-memory cardinality contributes `0` by `usedMemory_card_le`, the register contributes at most `C * Nat.log2 w.n + C` by `reg_bound`, and the label charge at most `2 * Nat.log2 w.n + 2` by `label_bits_le`. -/
theorem bits_le {step : Step} {out : Out} {C : ℕ} (hC : AbsSpec step out C)
    {w : GraphAgentInstance} (hw : parts_dispersed.instanceOk axes_dispersed w)
    (hkn : w.team = w.n) :
    model_dispersed.bits (bridgeAlg step out) w ≤ (C + 2) * Nat.log2 w.n + (C + 2) := by
  change Nat.clog 2 (parts_dispersed.usedMemory axes_dispersed w
      ((bridgeProgram step out).runProgram w.team)).card +
    parts_dispersed.registerBits axes_dispersed w ((bridgeProgram step out).runProgram w.team) +
    labelCharge' axes_dispersed.labelSpace w ≤ _
  have h1 : Nat.clog 2 (parts_dispersed.usedMemory axes_dispersed w
      ((bridgeProgram step out).runProgram w.team)).card = 0 :=
    Nat.le_zero.mp ((Nat.clog_mono_right 2 (usedMemory_card_le (step := step) (out := out) w)).trans
      (by simp))
  have h2 := (reg_bound hC hw hkn).2
  have h3 := label_bits_le hw hkn
  rw [h1, Nat.add_mul]
  omega

/-! ### An admitted instance with `k = n` -/

open MobilityMatters.Formalization MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.Compose MobilityMatters.Survey.BfsAgents.Models in
/-- The port graph with one node and no port. -/
def onePG0 : PortGraph (Fin 1) 0 where
  degree := fun _ => 0
  degree_le := fun _ => le_rfl
  nbr := fun v _ => v
  nbr_inj := fun _ p => p.elim0
  rev := fun _ p => p
  rev_valid := fun _ p => p.elim0
  rev_spec := fun _ p => p.elim0

open MobilityMatters.Formalization MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.Compose MobilityMatters.Survey.BfsAgents.Models in
/-- The instance with one node and one agent (labelled `0`). -/
def oneInst : GraphAgentInstance where
  n := 1
  D := 0
  G := onePG0
  H := ⊥
  hAdj := inferInstance
  compat := by
    intro v w
    simp only [SimpleGraph.bot_adj, false_iff, not_exists]
    exact fun p => p.elim0
  team := 1
  hteam := le_rfl
  start := fun _ => 0
  labels := fun _ => 0
  blackHole := 0
  goodCount := 1
  hgoodCount := le_rfl
  weights := fun _ => 0
  treasure := 0

open MobilityMatters.Formalization MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.Compose MobilityMatters.Survey.BfsAgents.Models in
/-- The graph `oneInst.H` of the one-node instance `oneInst` is connected: any two of its vertices are equal, since the vertex type is `Fin 1`. -/
theorem oneInst_connected : (oneInst.H).Connected := by
  have : Nonempty (Fin oneInst.n) := ⟨(0 : Fin 1)⟩
  exact ⟨fun u v => by rw [Subsingleton.elim (α := Fin 1) u v]⟩

open MobilityMatters.Formalization MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.Compose MobilityMatters.Survey.BfsAgents.Models in
/-- The one-node instance is admitted by `model_dispersed`. -/
theorem oneInst_ok : parts_dispersed.instanceOk axes_dispersed oneInst := by
  refine ⟨⟨le_rfl, le_rfl⟩, ?_, ?_, ⟨le_rfl, le_rfl, fun _ => rfl⟩, ?_, oneInst_connected,
    fun _ => oneInst_connected, fun _ u v huv => huv.symm, ?_, ?_⟩
  · intro a b _; exact Subsingleton.elim (α := Fin 1) a b
  · intro i; show 0 < 1; omega
  · intro a b _; exact Subsingleton.elim (α := Fin 1) a b
  · show 1 ≤ 1; exact le_rfl
  · exact ⟨partsOf_graphSize_ok axes_dispersed familyGoal oneInst, rfl,
      LabelSpaceOk.of_zero _ _ rfl⟩

open MobilityMatters.Formalization MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.Compose MobilityMatters.Survey.BfsAgents.Models in
/-- The row from `AbsSpec` (the body of `row_of_absSpec`). -/
theorem row_of_absSpec_aux (step : Step) (out : Out) (C : ℕ) (h : AbsSpec step out C) :
    Claims.bfs_agents.obligation_Chand2025Trees_dispersed_0 Models.model_dispersed
      Models.model_dispersed_assumptions := by
  unfold Claims.bfs_agents.obligation_Chand2025Trees_dispersed_0
  let alg := bridgeAlg step out
  have hadm : ∀ w, Covers model_dispersed .finite 0 alg w →
      parts_dispersed.instanceOk axes_dispersed w :=
    fun w hw => (composeU_admits axes_dispersed familyGoal false parts_dispersed alg w).1
      ((Covers_finite _ _ _ _).1 hw)
  refine ⟨alg, 0, ⟨⟨oneInst, ?_, rfl⟩, trivial,
    ⟨C + 2, fun w hw => ?_⟩, ⟨⟨C, fun w hw => ?_⟩, fun w hw => ?_⟩, fun w hw => ?_⟩⟩
  · exact (Covers_finite _ _ _ _).2
      ((composeU_admits axes_dispersed familyGoal false parts_dispersed alg oneInst).2 oneInst_ok)
  · exact bits_le h (hadm w hw.1) hw.2
  · exact (time_le h (hadm w hw.1) hw.2).1
  · exact (time_le h (hadm w hw.1) hw.2).2
  · exact solves h (hadm w hw.1) hw.2

/-- **The bridge**: any rule meeting the abstract specification proves the row over the generated
model (a uniform program with one state, one data value, no port register and the record in its
register executes the rule; its runs are the abstract run). -/
theorem row_of_absSpec (step : Step) (out : Out) (C : ℕ) (h : AbsSpec step out C) :
    Claims.bfs_agents.obligation_Chand2025Trees_dispersed_0 Models.model_dispersed
      Models.model_dispersed_assumptions := by
  exact row_of_absSpec_aux step out C h

end MobilityMatters.Survey.BfsAgents.DispersedAbs
