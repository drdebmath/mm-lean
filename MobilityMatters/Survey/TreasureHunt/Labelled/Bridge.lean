module

public import MobilityMatters.Formalization.Bound.TreasureHunt.Labelled
public import MobilityMatters.Survey.TreasureHunt.Labelled.Strategy
public import MobilityMatters.Graphs.PortGraphMask

@[expose] public section

/-!
# Treasure hunt with labelled nodes: from a good strategy to the survey row (hub task 913)

The engine half of `obligation_Bouchard2023Almost_labelled_0`: a good strategy
(`LabelledStrategy.Strategy.Good`) run by one agent of the engine, its register holding the
strategy's, gives the row at its bound model `model_labelled_firstHit_ballEdgesLog`.

**The program** (`huntProgram`): one agent, one state, one data value, a register. When the view
carries no node label it stays and keeps its register; otherwise it applies the strategy's
decision to the label, the degree, the arrival ports and the register. A move by an invalid port
(`p ≥ degree`) is read as a stay: the engine's `nbr` is unconstrained there, so a literal move
could jump out of the source's component, where `Good` says nothing, and break the time bound on
non-admitted worlds. The run is the strategy's walk on `fixInst w`, the instance with every
invalid port made a stay (same simple graph, start, labels and treasure; `run_vis`), so `Good`
applies to it. With hidden labels the agent never moves (`run_hid`).

**The time bound is read on every world** (`ClaimOn`, `leastTime` of the first-hit `TimeBound`):
labels visible and treasure reachable, `Good` (b) gives the first hit within
`C * (e(d) log₂ d) + C` (`time_le`); treasure unreachable, the walk never leaves the component
(`fix_run_reach`), so a bound can hold only vacuously or at `0`; labels hidden, the agent stays
at the start. The admitted worlds have one agent, visible labels and a connected graph
(`admitted_facts`); the register is bounded by `Good` (a) (`reg_le`), which gives `RegBoundedOn`.
The witness is one hunter on the 4-cycle with the treasure opposite (`ringInst`, radius 2).

| source | Lean | status |
|---|---|---|
| [Bouchard2023Almost] Theorem 5.1, from a good strategy | `row_of_good` | PROVED (CONDITIONAL: the hypothesis `S.Good C`, hub task 1867) |
| the class `2 ≤ srcRadius w` has an admitted member | `row_inhabited` | PROVED |
| the hunter's run is the strategy's walk on the fixed instance | `run_vis`, `run_hid`, `pos_eq` | PROVED |
-/

namespace MobilityMatters.Survey.TreasureHunt.LabelledBridge

open MobilityMatters.Survey.TreasureHunt.LabelledStrategy

open MobilityMatters.Graphs.AgentsRound in
/-- The port graph with every invalid port made a stay (`nbr v p = v` for `p ≥ degree v`), and
read back as itself (`rev v p = p`), as the engine reports the arrival port of an invalid port. -/
def fixG {V : Type*} {D : ℕ} (G : PortGraph V D) : PortGraph V D where
  degree := G.degree
  degree_le := G.degree_le
  nbr v p := if p.val < G.degree v then G.nbr v p else v
  nbr_inj v p q hp hq hpq := by
    show (if _ then _ else _) ≠ (if _ then _ else _)
    rw [ite_eq_left hp, ite_eq_left hq]
    exact G.nbr_inj v p q hp hq hpq
  rev v p := if p.val < G.degree v then G.rev v p else p
  rev_valid v p hp := by
    show (if p.val < G.degree v then G.rev v p else p).val <
      G.degree (if p.val < G.degree v then G.nbr v p else v)
    rw [ite_eq_left hp, ite_eq_left hp]
    exact G.rev_valid v p hp
  rev_spec v p hp := by
    show (if _ then _ else _) = _
    rw [ite_eq_left hp, ite_eq_left hp, ite_eq_left (G.rev_valid v p hp)]
    exact G.rev_spec v p hp

/-- `fixG` is the library's masked port graph `PortGraph.mask`. -/
theorem fixG_eq_mask {V : Type*} {D : ℕ} (G : MobilityMatters.Graphs.AgentsRound.PortGraph V D) :
    fixG G = G.mask := rfl

open MobilityMatters.Assemble.GraphAgents in
/-- The instance with every invalid port made a stay; everything else is the instance's. -/
def fixInst (w : GraphAgentInstance) : GraphAgentInstance :=
  { w with
    G := fixG w.G
    compat := fun v u => (w.compat v u).trans
      ⟨fun ⟨p, hp, hpu⟩ => ⟨p, hp, by
        show (if _ then _ else _) = _
        rw [ite_eq_left (show p.val < w.G.degree v from hp)]
        exact hpu⟩,
       fun ⟨p, hp, hpu⟩ => ⟨p, hp, by
        have : (fixG w.G).nbr v p = w.G.nbr v p := by
          show (if _ then _ else _) = _; rw [ite_eq_left (show p.val < w.G.degree v from hp)]
        exact this ▸ hpu⟩⟩ }

open MobilityMatters.Graphs.AgentsRound in
/-- The action of the hunter: a valid port is left by, anything else is a stay. -/
def huntAct {D : ℕ} (deg : ℕ) : Option (Fin D) → AgentAct (Fin D)
  | some p => if p.val < deg then .leave p else .stay
  | none => .stay

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents in
/-- The *Compute* of the hunter from the node label, the degree, the arrival ports and its light. -/
def huntCompute (S : Strategy) (D : ℕ) (node : Option ℕ) (deg : ℕ) (arr : Fin D → Fin D)
    (own : GraphAgentMem 1 D ℕ) : Fin 1 × GraphAgentMem 1 D ℕ × AgentAct (Fin D) :=
  match node with
  | none => (0, own, .stay)
  | some lab => (0, { own with reg := (S.dec D lab deg arr own.reg).1 },
      huntAct deg (S.dec D lab deg arr own.reg).2)

open MobilityMatters.Assemble.GraphAgents in
/-- **The hunter**: one agent, one state, a register holding the strategy's. With no node label
it stays; otherwise it applies the strategy, a move by an invalid port read as a stay. -/
def huntProgram (S : Strategy) : GraphAgentProgram where
  agents := 1
  hagents := le_rfl
  states := 1
  hstates := le_rfl
  dataStates := 1
  hdata := le_rfl
  usesReg := true
  init := 0
  initLight := fun _ => ⟨⟨none, 0⟩, none, S.init⟩
  compute := fun D _ snap => huntCompute S D snap.node snap.degree snap.arrival snap.own

open MobilityMatters.Assemble.GraphAgents in
/-- The hunter, with an output channel that produces nothing. -/
def huntAlgorithm (S : Strategy) : GraphAgentAlgorithm where
  program := huntProgram S
  output := fun _ => ⟨fun _ _ => ⟨none, none, none, none⟩⟩

/-- The hunter `huntProgram S` is `Silent`: its `compute` never reads another agent's light, so the output for every agent, configuration and adversary is definitionally the same. No hypothesis on `S` is needed. -/
theorem huntProgram_silent (S : Strategy) : (huntProgram S).Silent :=
  fun _ _ _ => rfl

open MobilityMatters.Assemble.GraphAgents in
/-- For a valid port `p` with `p.val < w.G.degree v`, fixing the port graph does not change where `p` leads: `(fixG w.G).nbr v p` is `w.G.nbr v p`. -/
theorem fixG_nbr_of_lt (w : GraphAgentInstance) (v : Fin w.n) (p : Fin w.D)
    (hp : p.val < w.G.degree v) : (fixG w.G).nbr v p = w.G.nbr v p := by
  show (if _ then _ else _) = _
  rw [ite_eq_left hp]

open MobilityMatters.Assemble.GraphAgents in
/-- For an invalid port `p` with `¬ p.val < w.G.degree v`, fixing the port graph makes `p` a stay: `(fixG w.G).nbr v p = v`. -/
theorem fixG_nbr_of_not_lt (w : GraphAgentInstance) (v : Fin w.n) (p : Fin w.D)
    (hp : ¬ p.val < w.G.degree v) : (fixG w.G).nbr v p = v := by
  show (if _ then _ else _) = _
  rw [ite_eq_right hp]

open MobilityMatters.Assemble.GraphAgents in
/-- A step of the fixed graph stays within the component. -/
theorem fix_step_reach (S : Strategy) (w : GraphAgentInstance) (x : Fin w.n × ℕ) :
    w.H.Reachable x.1 (S.step (fixInst w) x).1 := by
  unfold Strategy.step
  rcases (S.dec (fixInst w).D ((fixInst w).nodeLabel x.1) ((fixInst w).G.degree x.1)
    ((fixInst w).G.rev x.1) x.2).2 with _ | p
  · exact SimpleGraph.Reachable.refl _
  · show w.H.Reachable x.1 ((fixG w.G).nbr x.1 p)
    by_cases hp : p.val < w.G.degree x.1
    · rw [fixG_nbr_of_lt w _ p hp]
      exact SimpleGraph.Adj.reachable ((w.compat _ _).2 ⟨p, hp, rfl⟩)
    · rw [fixG_nbr_of_not_lt w _ p hp]

open MobilityMatters.Assemble.GraphAgents in
/-- The strategy walk on the fixed instance stays in the start component: for every round `j`, `(S.run (fixInst w) j).1` is reachable in `w.H` from `w.start ⟨0, w.hteam⟩`. This uses only that a step either stays or follows a valid port, and invalid ports are stays in `fixInst w`. -/
theorem fix_run_reach (S : Strategy) (w : GraphAgentInstance) :
    ∀ j, w.H.Reachable (w.start ⟨0, w.hteam⟩) (S.run (fixInst w) j).1
  | 0 => SimpleGraph.Reachable.refl _
  | j + 1 => by
    have h := fix_step_reach S w (S.run (fixInst w) j)
    rw [Strategy.run, Function.iterate_succ_apply', ← Strategy.run]
    exact (fix_run_reach S w j).trans h

open MobilityMatters.Assemble.GraphAgents in
/-- A step of the strategy on the fixed instance, from the decision. -/
theorem step_fix (S : Strategy) (w : GraphAgentInstance) (v : Fin w.n) (r r' : ℕ)
    (o : Option (Fin w.D))
    (h : S.dec w.D (w.nodeLabel v) (w.G.degree v) ((fixG w.G).rev v) r = (r', o)) :
    S.step (fixInst w) (v, r) = (o.elim v ((fixG w.G).nbr v), r') := by
  have h' : S.dec (fixInst w).D ((fixInst w).nodeLabel v) ((fixInst w).G.degree v)
      ((fixInst w).G.rev v) r = (r', o) := h
  unfold Strategy.step
  dsimp only
  rw [h']
  cases o <;> rfl

/-! ## One round -/

open MobilityMatters.Common MobilityMatters.Graphs.AgentsRound in
open MobilityMatters.Assemble.GraphAgents in
/-- The node and the register of the hunter. -/
def xOf {S : Strategy} {w : GraphAgentInstance}
    (c : Configuration (graphAgentSystem w (huntProgram S)) (huntProgram S).stateType)
    (i : Fin (huntProgram S).agents) : Fin w.n × ℕ :=
  ((c i).1.1, (c i).1.2.reg)

open MobilityMatters.Common MobilityMatters.Graphs.AgentsRound in
open MobilityMatters.Assemble.GraphAgents in
/-- The `node` field of the hunter's look in instance `w` is `some (w.nodeLabel (c i).1.1)` when `w.labelsVisible` holds, and `none` otherwise. The adversary `adv` and configuration `c` matter only through the current node `(c i).1.1`. -/
theorem look_node {S : Strategy} {w : GraphAgentInstance}
    (adv : (graphAgentSystem w (huntProgram S)).Adv)
    (c : Configuration (graphAgentSystem w (huntProgram S)) (huntProgram S).stateType)
    (i : Fin (huntProgram S).agents) :
    ((graphAgentSystem w (huntProgram S)).look adv (fun j => (c j).1) i).node =
      if w.labelsVisible then some (w.nodeLabel (c i).1.1) else none := rfl

open MobilityMatters.Common MobilityMatters.Graphs.AgentsRound in
open MobilityMatters.Assemble.GraphAgents in
/-- With visible labels (`hv : w.labelsVisible = true`), one engine step of the hunter at an active agent `i` advances the pair (node, register) by exactly one strategy step: `xOf` of the stepped configuration is `S.step (fixInst w)` applied to `xOf c i`. The adversary and the other agents do not affect this agent's state. -/
theorem step_vis {S : Strategy} {w : GraphAgentInstance} (hv : w.labelsVisible = true)
    (active : Set (Fin (huntProgram S).agents)) (adv : (graphAgentSystem w (huntProgram S)).Adv)
    (c : Configuration (graphAgentSystem w (huntProgram S)) (huntProgram S).stateType)
    (i : Fin (huntProgram S).agents) (hi : i ∈ active) :
    xOf (step (graphAgentSystem w (huntProgram S)) ((huntProgram S).toAlgorithm w) active adv c) i =
      S.step (fixInst w) (xOf (w := w) c i) := by
  have hn := look_node adv c i
  rw [hv, ite_eq_left rfl] at hn
  have hc : (huntProgram S).compute w.D (c i).2
      ((graphAgentSystem w (huntProgram S)).look adv (fun j => (c j).1) i) =
      ((huntProgram S).zeroState, { (c i).1.2 with
          reg := (S.dec w.D (w.nodeLabel (c i).1.1) (w.G.degree (c i).1.1)
          ((fixG w.G).rev (c i).1.1) (c i).1.2.reg).1 },
        huntAct (w.G.degree (c i).1.1) (S.dec w.D (w.nodeLabel (c i).1.1) (w.G.degree (c i).1.1)
          ((fixG w.G).rev (c i).1.1) (c i).1.2.reg).2) := by
    show huntCompute S w.D _ _ _ _ = _
    rw [hn]
    rfl
  unfold xOf step
  simp only [hi, ite_true]
  simp only [GraphAgentProgram.toAlgorithm, GraphAgentProgram.computeFixed, hc]
  rcases hd : S.dec w.D (w.nodeLabel (c i).1.1) (w.G.degree (c i).1.1) ((fixG w.G).rev (c i).1.1)
    (c i).1.2.reg with ⟨r, o⟩
  refine Eq.trans ?_ (step_fix S w _ _ _ _ hd).symm
  rcases o with _ | p
  · rfl
  · by_cases hp : p.val < w.G.degree (c i).1.1
    · simp only [huntAct, hp, ↓reduceIte, Option.elim]
      rw [fixG_nbr_of_lt w _ p hp]
      exact Prod.ext (if_pos hp) rfl
    · simp only [huntAct, hp, ↓reduceIte, Option.elim]
      rw [fixG_nbr_of_not_lt w _ p hp]
      rfl

open MobilityMatters.Common MobilityMatters.Graphs.AgentsRound in
open MobilityMatters.Assemble.GraphAgents in
/-- With hidden labels (`hv : w.labelsVisible = false`), one engine step leaves agent `i` where it was: the first component of the stepped configuration equals `(c i).1`. The agent may or may not be active; with no label it stays, and an inactive agent does not move. -/
theorem step_hid {S : Strategy} {w : GraphAgentInstance} (hv : w.labelsVisible = false)
    (active : Set (Fin (huntProgram S).agents)) (adv : (graphAgentSystem w (huntProgram S)).Adv)
    (c : Configuration (graphAgentSystem w (huntProgram S)) (huntProgram S).stateType)
    (i : Fin (huntProgram S).agents) :
    (step (graphAgentSystem w (huntProgram S)) ((huntProgram S).toAlgorithm w) active adv c i).1 =
      (c i).1 := by
  have hn := look_node adv c i
  rw [hv] at hn
  have hc : (huntProgram S).compute w.D (c i).2
      ((graphAgentSystem w (huntProgram S)).look adv (fun j => (c j).1) i) =
      ((huntProgram S).zeroState, (c i).1.2, .stay) := by
    show huntCompute S w.D _ _ _ _ = _
    rw [hn]
    rfl
  unfold step
  by_cases hi : i ∈ active
  · simp only [hi, ite_true]
    simp only [GraphAgentProgram.toAlgorithm, GraphAgentProgram.computeFixed, hc]
    rfl
  · simp only [hi, ite_false]

/-! ## The runs -/

open MobilityMatters.Common MobilityMatters.Graphs.AgentsRound in
open MobilityMatters.Assemble.GraphAgents in
/-- The hunter, as an agent index. -/
def i0 (S : Strategy) : Fin (huntProgram S).agents := ⟨0, (huntProgram S).hagents⟩

open MobilityMatters.Common MobilityMatters.Graphs.AgentsRound in
open MobilityMatters.Assemble.GraphAgents in
/-- Where the hunter stands at round `t`: the walk of the strategy on the fixed instance when the
labels are visible, the start otherwise. -/
noncomputable def posF (S : Strategy) (w : GraphAgentInstance) (t : ℕ) : Fin w.n :=
  if w.labelsVisible then (S.run (fixInst w) t).1 else w.start ⟨0, w.hteam⟩

open MobilityMatters.Common MobilityMatters.Graphs.AgentsRound in
open MobilityMatters.Assemble.GraphAgents MobilityMatters.Survey.TreasureHunt.Models in
/-- In a fault-free, fully synchronous execution `e` starting from the labelled first-hit initial configuration, with `h : (huntProgram S).agents = w.team` and visible labels (`hv`), the hunter `i0 S` follows the strategy walk at every round: `xOf (e.conf t) (i0 S) = S.run (fixInst w) t` for all `t`. -/
theorem run_vis {S : Strategy} {w : GraphAgentInstance} {h : (huntProgram S).agents = w.team}
    (e : RelaxedExecution (graphAgentSystem w (huntProgram S)) ((huntProgram S).toAlgorithm w))
    (hfol : NoFaults e) (hs : Schedule.IsFSync e.sched)
    (h0 : e.conf 0 = parts_labelled_firstHit.initialConf w (huntProgram S) h)
    (hv : w.labelsVisible = true) :
    ∀ t, xOf (e.conf t) (i0 S) = S.run (fixInst w) t
  | 0 => by rw [h0]; rfl
  | t + 1 => by
    have hc : e.conf (t + 1) = step (graphAgentSystem w (huntProgram S))
        ((huntProgram S).toAlgorithm w) (e.sched t) (e.adv t) (e.conf t) := funext (hfol t)
    rw [hc, step_vis hv _ _ _ _ (by rw [hs t]; exact Set.mem_univ _), run_vis e hfol hs h0 hv t]
    exact (Function.iterate_succ_apply' (S.step (fixInst w)) t _).symm

open MobilityMatters.Common MobilityMatters.Graphs.AgentsRound in
open MobilityMatters.Assemble.GraphAgents in
/-- In a fault-free execution `e` with hidden labels (`hv : w.labelsVisible = false`), the hunter `i0 S` never moves: its position `(e.conf t (i0 S)).1` equals its position at round `0` for every `t`. -/
theorem run_hid {S : Strategy} {w : GraphAgentInstance}
    (e : RelaxedExecution (graphAgentSystem w (huntProgram S)) ((huntProgram S).toAlgorithm w))
    (hfol : NoFaults e) (hv : w.labelsVisible = false) :
    ∀ t, (e.conf t (i0 S)).1 = (e.conf 0 (i0 S)).1
  | 0 => rfl
  | t + 1 => by
    rw [show e.conf (t + 1) (i0 S) = _ from hfol t (i0 S), step_hid hv, run_hid e hfol hv t]

open MobilityMatters.Common MobilityMatters.Graphs.AgentsRound in
open MobilityMatters.Assemble.GraphAgents MobilityMatters.Survey.TreasureHunt.Models in
/-- The hunter's node at round `t` is given by `posF S w t`: in a fault-free, fully synchronous execution `e` starting from the labelled first-hit initial configuration, `(e.conf t (i0 S)).1.1 = posF S w t`. This holds whether or not labels are visible, with `posF` switching between the strategy walk on `fixInst w` and the start node. -/
theorem pos_eq {S : Strategy} {w : GraphAgentInstance} {h : (huntProgram S).agents = w.team}
    (e : RelaxedExecution (graphAgentSystem w (huntProgram S)) ((huntProgram S).toAlgorithm w))
    (hfol : NoFaults e) (hs : Schedule.IsFSync e.sched)
    (h0 : e.conf 0 = parts_labelled_firstHit.initialConf w (huntProgram S) h) (t : ℕ) :
    (e.conf t (i0 S)).1.1 = posF S w t := by
  cases hb : w.labelsVisible
  · rw [run_hid e hfol hb t, h0]
    simp only [posF, hb, Bool.false_eq_true]
    rfl
  · simp only [posF, hb]
    exact congrArg Prod.fst (run_vis e hfol hs h0 hb t)

open MobilityMatters.Common MobilityMatters.Graphs.AgentsRound in
open MobilityMatters.Assemble.GraphAgents MobilityMatters.Survey.TreasureHunt.Models in
/-- If every register value of the strategy walk on `fixInst w` is at most `B` (`hB`), then in a fault-free, fully synchronous execution `e` starting from the labelled first-hit initial configuration, the hunter's register `(e.conf t (i0 S)).1.2.reg` is at most `B` at every round `t`. The bound is read from `hB` at `t` when labels are visible and at round `0` when they are hidden, since the hunter then stays put. -/
theorem reg_le {S : Strategy} {w : GraphAgentInstance} {h : (huntProgram S).agents = w.team}
    (e : RelaxedExecution (graphAgentSystem w (huntProgram S)) ((huntProgram S).toAlgorithm w))
    (hfol : NoFaults e) (hs : Schedule.IsFSync e.sched)
    (h0 : e.conf 0 = parts_labelled_firstHit.initialConf w (huntProgram S) h) {B : ℕ}
    (hB : ∀ j, (S.run (fixInst w) j).2 ≤ B) (t : ℕ) :
    @LE.le ℕ _ (e.conf t (i0 S)).1.2.reg B := by
  cases hb : w.labelsVisible
  · rw [run_hid e hfol hb t]
    have : (e.conf 0 (i0 S)).1.2.reg = (S.run (fixInst w) 0).2 := by rw [h0]; rfl
    rw [this]
    exact hB 0
  · rw [show (e.conf t (i0 S)).1.2.reg = (S.run (fixInst w) t).2 from
      congrArg Prod.snd (run_vis e hfol hs h0 hb t)]
    exact hB t

/-! ## The model -/

open MobilityMatters.Common MobilityMatters.Graphs.AgentsRound MobilityMatters.Formalization in
open MobilityMatters.Assemble.GraphAgents MobilityMatters.Assemble.GraphAgents.Compose in
open MobilityMatters.Survey.TreasureHunt.Models in
/-- The hunter as an algorithm of the bound model (it is silent). -/
def huntAlgo (S : Strategy) : model_labelled_firstHit_ballEdgesLog.Algo :=
  ⟨huntAlgorithm S, fun _ => huntProgram_silent S⟩

open MobilityMatters.Common MobilityMatters.Graphs.AgentsRound MobilityMatters.Formalization in
open MobilityMatters.Assemble.GraphAgents MobilityMatters.Assemble.GraphAgents.Compose in
open MobilityMatters.Survey.TreasureHunt.Models in
/-- If `t0` is a least first-hit time for `B` in the sense that whenever some `t` satisfies `B h t` then `B h t0` does too, then `leastTime B ≤ t0`. The conclusion is vacuous when no `t` satisfies `B h t`, in which case `leastTime B = 0`. -/
theorem leastTime_le {a : GraphAgentAlgorithm} {w : GraphAgentInstance}
    (B : a.program.agents = w.team → ℕ → Prop) (t0 : ℕ)
    (hB : ∀ h : a.program.agents = w.team, (∃ t, B h t) → B h t0) : leastTime B ≤ t0 := by
  classical
  unfold leastTime
  split_ifs with h h2
  · exact Nat.find_min' h2 (hB h h2)
  · exact Nat.zero_le _
  · exact Nat.zero_le _

open MobilityMatters.Common MobilityMatters.Graphs.AgentsRound MobilityMatters.Formalization in
open MobilityMatters.Assemble.GraphAgents MobilityMatters.Assemble.GraphAgents.Compose in
open MobilityMatters.Survey.TreasureHunt.Models in
/-- A time bound from a first hit of the fixed walk. -/
theorem tb_of (S : Strategy) (w : GraphAgentInstance)
    (h : (huntAlgorithm S).program.agents = w.team)
    (t : ℕ) (hpos : ∃ r ≤ t, posF S w r = w.treasure) :
    parts_labelled_firstHit.TimeBound axes_labelled (huntAlgorithm S) w h t := by
  intro e hs h0 hok
  obtain ⟨r, hr, hpr⟩ := hpos
  exact ⟨r, by omega, (pos_eq (h := h) e hok.1 hs h0 r).trans hpr⟩

open MobilityMatters.Common MobilityMatters.Graphs.AgentsRound MobilityMatters.Formalization in
open MobilityMatters.Assemble.GraphAgents MobilityMatters.Assemble.GraphAgents.Compose in
open MobilityMatters.Survey.TreasureHunt.Models in
/-- **The time bound on every world**, admitted or not. -/
theorem time_le (S : Strategy) (C : ℕ) (hG : S.Good C) (w : GraphAgentInstance) :
    leastTime (parts_labelled_firstHit.TimeBound axes_labelled (huntAlgorithm S) w) ≤
      C * (ballEdges w (max 2 (treasureDist w)) * Nat.log 2 (max 2 (treasureDist w))) + C := by
  by_cases hv : w.labelsVisible = true
  · by_cases hr : w.H.Reachable (w.start ⟨0, w.hteam⟩) w.treasure
    · obtain ⟨j, hj, hjv⟩ := (hG (fixInst w)).2 w.treasure hr
      refine le_trans (leastTime_le _ j fun h _ => tb_of S w h j ⟨j, le_rfl, ?_⟩) hj
      simp only [posF, hv]
      exact hjv
    · refine le_trans (leastTime_le _ 0 fun h ⟨t, hTB⟩ => ?_) (Nat.zero_le _)
      intro e hs h0 hok
      obtain ⟨r, -, hpr⟩ := hTB e hs h0 hok
      exfalso
      have hp := (pos_eq (h := h) e hok.1 hs h0 r).symm.trans hpr
      simp only [posF, hv] at hp
      exact hr (hp ▸ fix_run_reach S w r)
  · refine le_trans (leastTime_le _ 0 fun h ⟨t, hTB⟩ => ?_) (Nat.zero_le _)
    intro e hs h0 hok
    obtain ⟨r, -, hpr⟩ := hTB e hs h0 hok
    have hp := (pos_eq (h := h) e hok.1 hs h0 r).symm.trans hpr
    simp only [posF, hv] at hp
    refine ⟨0, Nat.zero_le _, (pos_eq (h := h) e hok.1 hs h0 0).trans ?_⟩
    simp only [posF, hv]
    exact hp

open MobilityMatters.Common MobilityMatters.Graphs.AgentsRound MobilityMatters.Formalization in
open MobilityMatters.Assemble.GraphAgents MobilityMatters.Assemble.GraphAgents.Compose in
open MobilityMatters.Survey.TreasureHunt.Models in
/-- The admitted worlds: one agent, labels visible, a connected graph. -/
theorem admitted_facts (S : Strategy) (w : GraphAgentInstance)
    (hw : model_labelled_firstHit_ballEdgesLog.admits (huntAlgo S) w) :
    w.team = 1 ∧ w.labelsVisible = true ∧ w.H.Connected := by
  obtain ⟨hteam, hinst⟩ := hw
  obtain ⟨-, -, -, -, -, htop, -, -, -, -, hnode, -⟩ := hinst
  exact ⟨hteam, hnode, htop⟩

open MobilityMatters.Common MobilityMatters.Graphs.AgentsRound MobilityMatters.Formalization in
open MobilityMatters.Assemble.GraphAgents MobilityMatters.Assemble.GraphAgents.Compose in
open MobilityMatters.Survey.TreasureHunt.Models in
/-- On an admitted world the hunter reaches the treasure within the bound. -/
theorem admitted_hit (S : Strategy) (C : ℕ) (hG : S.Good C) (w : GraphAgentInstance)
    (hv : w.labelsVisible = true) (hc : w.H.Connected) :
    ∃ j, posF S w j = w.treasure := by
  obtain ⟨j, -, hjv⟩ := (hG (fixInst w)).2 w.treasure (hc.preconnected _ _)
  refine ⟨j, ?_⟩
  simp only [posF, hv]
  exact hjv

open MobilityMatters.Common MobilityMatters.Graphs.AgentsRound MobilityMatters.Formalization in
open MobilityMatters.Assemble.GraphAgents MobilityMatters.Assemble.GraphAgents.Compose in
open MobilityMatters.Survey.TreasureHunt.Models in
/-- **The hunter solves every admitted world.** -/
theorem hunt_solves (S : Strategy) (C : ℕ) (hG : S.Good C) (w : GraphAgentInstance)
    (hw : model_labelled_firstHit_ballEdgesLog.admits (huntAlgo S) w) :
    model_labelled_firstHit_ballEdgesLog.Solves (huntAlgo S) w := by
  obtain ⟨hteam, hv, hc⟩ := admitted_facts S w hw
  obtain ⟨j, hj⟩ := admitted_hit S C hG w hv hc
  obtain ⟨B, hB⟩ := (hG (fixInst w)).1
  have h : (huntAlgorithm S).program.agents = w.team := hteam.symm
  change Parts.graphTask parts_labelled_firstHit axes_labelled (huntAlgorithm S) w
    (fun e => treasureHuntRead e)
  refine ⟨h, ⟨fun _ => huntProgram_silent S, ⟨Nat.size B, ?_⟩⟩, fun _ => hteam,
    fun hx => absurd (hx : GraphAgentFamily.treasureHunt = GraphAgentFamily.rendezvous)
      (by decide), fun h' e hs h0 hok => ⟨j, (pos_eq (h := h') e hok.1 hs h0 j).trans hj⟩⟩
  rintro _ ⟨r, ⟨h', e, t, i, hs, h0, hok, -, -, rfl⟩, rfl⟩
  have hi : i = i0 S :=
    Fin.ext (by have := i.isLt; change i.val < 1 at this; change i.val = 0; omega)
  subst hi
  show Nat.size _ ≤ _
  exact Nat.size_le_size (reg_le (h := h') e hok.1 hs h0 hB t)

open MobilityMatters.Common MobilityMatters.Graphs.AgentsRound MobilityMatters.Formalization in
open MobilityMatters.Assemble.GraphAgents MobilityMatters.Assemble.GraphAgents.Compose in
open MobilityMatters.Survey.TreasureHunt.Models in
/-- The ring of four nodes. -/
def ring4PortGraph : PortGraph (Fin 4) 2 where
  degree := fun _ => 2
  degree_le := fun _ => le_rfl
  nbr := fun v p =>
    if p.val = 0 then ⟨(v.val + 1) % 4, Nat.mod_lt _ (by omega)⟩
    else ⟨(v.val + 3) % 4, Nat.mod_lt _ (by omega)⟩
  nbr_inj := by
    intro v p q _ _ hpq
    fin_cases p <;> fin_cases q
    · exact absurd rfl hpq
    · fin_cases v <;> decide
    · fin_cases v <;> decide
    · exact absurd rfl hpq
  rev := fun _ p => ⟨1 - p.val, by omega⟩
  rev_valid := by
    intro v p _
    fin_cases p <;> fin_cases v <;> decide
  rev_spec := by
    intro v p _
    fin_cases p <;> fin_cases v <;> decide

open MobilityMatters.Common MobilityMatters.Graphs.AgentsRound MobilityMatters.Formalization in
open MobilityMatters.Assemble.GraphAgents MobilityMatters.Assemble.GraphAgents.Compose in
open MobilityMatters.Survey.TreasureHunt.Models in
/-- One hunter on the ring of four nodes, labels visible, the treasure opposite the start. -/
def ringInst : GraphAgentInstance where
  n := 4
  D := 2
  G := ring4PortGraph
  H := SimpleGraph.cycleGraph 4
  hAdj := inferInstance
  compat := by decide
  team := 1
  hteam := le_rfl
  start := fun _ => 0
  labels := fun i => i.val
  blackHole := 0
  goodCount := 1
  hgoodCount := le_rfl
  weights := fun _ => 0
  treasure := 2
  labelsVisible := true

open MobilityMatters.Common MobilityMatters.Graphs.AgentsRound MobilityMatters.Formalization in
open MobilityMatters.Assemble.GraphAgents MobilityMatters.Assemble.GraphAgents.Compose in
open MobilityMatters.Survey.TreasureHunt.Models in
theorem ringInst_connected : ringInst.H.Connected :=
  MobilityMatters.Graphs.cycleGraph_connected_of_three (by decide)

open MobilityMatters.Common MobilityMatters.Graphs.AgentsRound MobilityMatters.Formalization in
open MobilityMatters.Assemble.GraphAgents MobilityMatters.Assemble.GraphAgents.Compose in
open MobilityMatters.Survey.TreasureHunt.Models in
theorem ringInst_ok : parts_labelled_firstHit.instanceOk axes_labelled ringInst :=
  ⟨le_rfl, trivial, fun i => i.isLt, ⟨le_rfl, le_rfl, fun _ => rfl⟩, trivial, ringInst_connected,
    fun _ => ringInst_connected, fun _ _ _ huv => huv.symm, le_rfl,
    ⟨inferInstance, fun _ => Set.toFinite _⟩, rfl, LabelSpaceOk.of_zero _ _ rfl⟩

open MobilityMatters.Common MobilityMatters.Graphs.AgentsRound MobilityMatters.Formalization in
open MobilityMatters.Assemble.GraphAgents MobilityMatters.Assemble.GraphAgents.Compose in
open MobilityMatters.Survey.TreasureHunt.Models in
theorem ringInst_radius : 2 ≤ srcRadius ringInst := by
  have hc : (SimpleGraph.cycleGraph 4).Connected := ringInst_connected
  have key : 2 ≤ (SimpleGraph.cycleGraph 4).dist 0 2 := by
    have h0' : (SimpleGraph.cycleGraph 4).dist 0 2 ≠ 0 := fun h =>
      absurd (hc.dist_eq_zero_iff.1 h) (by decide)
    have h1' : (SimpleGraph.cycleGraph 4).dist 0 2 ≠ 1 := fun h =>
      absurd (SimpleGraph.dist_eq_one_iff_adj.1 h) (by decide)
    omega
  unfold srcRadius
  exact key.trans (Finset.le_sup (f := fun v : Fin 4 => (SimpleGraph.cycleGraph 4).dist 0 v)
    (Finset.mem_univ 2))

open MobilityMatters.Common MobilityMatters.Graphs.AgentsRound MobilityMatters.Formalization in
open MobilityMatters.Assemble.GraphAgents MobilityMatters.Assemble.GraphAgents.Compose in
open MobilityMatters.Survey.TreasureHunt.Models in
theorem ringInst_admits (S : Strategy) :
    model_labelled_firstHit_ballEdgesLog.admits (huntAlgo S) ringInst :=
  ⟨rfl, ringInst_ok⟩

/-- A good strategy gives the row at its bound model. -/
theorem row_of_good (S : Strategy) (C : ℕ) (h : S.Good C) :
    Claims.treasure_hunt.obligation_Bouchard2023Almost_labelled_0_at_model := by
  refine ⟨huntAlgo S, fun _ => rfl, trivial, trivial, ⟨⟨C, fun w => time_le S C h w⟩, fun w hw => ?_⟩,
    ⟨ringInst, ringInst_admits S, ringInst_radius⟩, fun w hw _ => hunt_solves S C h w hw⟩
  obtain ⟨hteam, hv, hc⟩ := admitted_facts S w hw
  obtain ⟨j, hj⟩ := admitted_hit S C h w hv hc
  exact ⟨hteam.symm, j, tb_of S w hteam.symm j ⟨j, le_rfl, hj⟩⟩

/-- The class of the row has a member the model admits for some program. -/
theorem row_inhabited :
    Claims.treasure_hunt.obligation_Bouchard2023Almost_labelled_0_at_model_inhabited :=
  ⟨huntAlgo ⟨0, fun _ _ _ _ r => (r, none)⟩, ringInst, ringInst_admits _, ringInst_radius⟩

end MobilityMatters.Survey.TreasureHunt.LabelledBridge
