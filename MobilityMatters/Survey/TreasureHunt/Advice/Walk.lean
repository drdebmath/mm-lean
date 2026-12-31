module

public import MobilityMatters.Survey.TreasureHunt.AdviceModel
public import MobilityMatters.Graphs.PortGraphMask

@[expose] public section

/-!
# Treasure hunt with advice: a walker with a register, run by one agent (hub task #2977, piece)

The engine half of the rows of [Miller2015Tradeoffs] (Thms 3.1 p.11 and 4.1 p.14) over
`model_advice_cost` (`Survey/TreasureHunt/AdviceModel.lean`).  A **walker** is a hunter with an
unbounded register: an initial register and a decision from the degree bound, the label of the
node, its degree, the arrival ports of its ports and the register, returning the new register and
the port to leave by (`none`: stay).  A port `p ≥ degree` is read as a stay.  On an instance the
walker is a deterministic walk (`Walker.run`); `Walker.Hits S w c` says that its register is
bounded and that it stands on the treasure at some step after at most `c` edge traversals
(`MoveCost`).  `walkAlgo S` is the walker run by one agent of the labelled first-hit model (the
pattern of `Labelled/Bridge.lean`, task 913, whose import closure is too large to import here; the
invalid-port stay is in the walk itself, so no `fixInst` is needed).

| Source | Lean | Status |
|---|---|---|
| the hunter of §1 (p.1) as a register walker | `Walker`, `Walker.step`, `Walker.run`, `Walker.Hits` | DEFINED |
| the walker as one agent of `model_labelled_firstHit` | `walkProgram`, `walkAlgorithm`, `walkAlgo` | DEFINED |
| a round of the engine with visible labels is a step of the walk | `step_eq`, `step_vis`, `run_vis` | PROVED |
| a hit of the walk within `C` traversals solves the instance at cost `C` | `walk_solves` | PROVED |
-/

namespace MobilityMatters.Survey.TreasureHunt.AdviceWalk

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.TreasureHunt.Models

/-- A hunter with a register: the initial register, and the decision from the degree bound `D`,
the label of the node, its degree, the arrival ports and the register. -/
structure Walker where
  init : ℕ
  dec : (D : ℕ) → ℕ → ℕ → (Fin D → Fin D) → ℕ → ℕ × Option (Fin D)

/-- The arrival ports the engine shows at the node `v`: the reverse port at a valid port, the
port itself at an invalid one (`AgentsRound.agentSystem`). -/
def arrAt (w : GraphAgentInstance) (v : Fin w.n) : Fin w.D → Fin w.D :=
  fun p => if p.val < w.G.degree v then w.G.rev v p else p

/-- `arrAt` is the reverse-port map of `PortGraph.mask`. -/
theorem arrAt_eq_mask (w : GraphAgentInstance) (v : Fin w.n) : arrAt w v = w.G.mask.rev v := rfl

/-- One step of the walk: a valid port is left by; an invalid port or `none` is a stay. -/
def Walker.step (S : Walker) (w : GraphAgentInstance) (x : Fin w.n × ℕ) : Fin w.n × ℕ :=
  ((match (S.dec w.D (w.nodeLabel x.1) (w.G.degree x.1) (arrAt w x.1) x.2).2 with
    | some p => if p.val < w.G.degree x.1 then w.G.nbr x.1 p else x.1
    | none => x.1),
   (S.dec w.D (w.nodeLabel x.1) (w.G.degree x.1) (arrAt w x.1) x.2).1)

/-- The walk from the start of agent `0` after `j` steps: node and register. -/
def Walker.run (S : Walker) (w : GraphAgentInstance) (j : ℕ) : Fin w.n × ℕ :=
  (S.step w)^[j] (w.start ⟨0, w.hteam⟩, S.init)

/-- The register is bounded, and the walk stands on the treasure at some step after at most `c`
edge traversals. -/
def Walker.Hits (S : Walker) (w : GraphAgentInstance) (c : ℕ) : Prop :=
  (∃ B : ℕ, ∀ j, (S.run w j).2 ≤ B) ∧
    ∃ j, (S.run w j).1 = w.treasure ∧ MoveCost (fun t => (S.run w t).1) j ≤ c

open MobilityMatters.Graphs.AgentsRound in
/-- The action: a valid port is left by, anything else is a stay. -/
def walkAct {D : ℕ} (deg : ℕ) : Option (Fin D) → AgentAct (Fin D)
  | some p => if p.val < deg then .leave p else .stay
  | none => .stay

open MobilityMatters.Graphs.AgentsRound in
/-- The *Compute* of the walker: with no node label it stays; otherwise it applies the decision. -/
def walkCompute (S : Walker) (D : ℕ) (node : Option ℕ) (deg : ℕ) (arr : Fin D → Fin D)
    (own : GraphAgentMem 1 D ℕ) : Fin 1 × GraphAgentMem 1 D ℕ × AgentAct (Fin D) :=
  match node with
  | none => (0, own, .stay)
  | some lab => (0, { own with reg := (S.dec D lab deg arr own.reg).1 },
      walkAct deg (S.dec D lab deg arr own.reg).2)

/-- The program: one agent, one state, a register holding the walker's. -/
def walkProgram (S : Walker) : GraphAgentProgram where
  agents := 1
  hagents := le_rfl
  states := 1
  hstates := le_rfl
  dataStates := 1
  hdata := le_rfl
  usesReg := true
  init := 0
  initLight := fun _ => ⟨⟨none, 0⟩, none, S.init⟩
  compute := fun D _ snap => walkCompute S D snap.node snap.degree snap.arrival snap.own

/-- The walker, with an output channel that produces nothing. -/
def walkAlgorithm (S : Walker) : GraphAgentAlgorithm where
  program := walkProgram S
  output := fun _ => ⟨fun _ _ => ⟨none, none, none, none⟩⟩

/-- The walker reads no other agent. -/
theorem walkProgram_silent (S : Walker) : (walkProgram S).Silent :=
  fun _ _ _ => rfl

/-- The walker as an algorithm of the hunt with a budget (`model_advice_hunt`). -/
def walkAlgo (S : Walker) : model_advice_hunt.Algo :=
  ⟨walkAlgorithm S, fun _ => walkProgram_silent S⟩

/-! ## The run of the engine is the walk (the pattern of `Labelled/Bridge.lean`, task 913) -/

open MobilityMatters.Common MobilityMatters.Graphs.AgentsRound in
/-- The node and the register of the hunter in a configuration. -/
def xOf {S : Walker} {w : GraphAgentInstance}
    (c : Configuration (graphAgentSystem w (walkProgram S)) (walkProgram S).stateType)
    (i : Fin (walkProgram S).agents) : Fin w.n × ℕ :=
  ((c i).1.1, (c i).1.2.reg)

/-- Where a step from `v` by the decision `o` leads: a valid port is left by, anything else is a
stay. -/
def walkTo (w : GraphAgentInstance) (v : Fin w.n) : Option (Fin w.D) → Fin w.n
  | some p => if p.val < w.G.degree v then w.G.nbr v p else v
  | none => v

/-- A step of the walk, from the decision. -/
theorem step_eq (S : Walker) (w : GraphAgentInstance) (v : Fin w.n) (r r' : ℕ)
    (o : Option (Fin w.D))
    (h : S.dec w.D (w.nodeLabel v) (w.G.degree v) (arrAt w v) r = (r', o)) :
    S.step w (v, r) = (walkTo w v o, r') := by
  unfold Walker.step
  dsimp only
  rw [h]
  cases o <;> rfl

open MobilityMatters.Common MobilityMatters.Graphs.AgentsRound in
/-- One active round of the engine with visible labels is one step of the walk. -/
theorem step_vis {S : Walker} {w : GraphAgentInstance} (hv : w.labelsVisible = true)
    (active : Set (Fin (walkProgram S).agents)) (adv : (graphAgentSystem w (walkProgram S)).Adv)
    (c : Configuration (graphAgentSystem w (walkProgram S)) (walkProgram S).stateType)
    (i : Fin (walkProgram S).agents) (hi : i ∈ active) :
    xOf (step (graphAgentSystem w (walkProgram S)) ((walkProgram S).toAlgorithm w) active adv c) i =
      S.step w (xOf (w := w) c i) := by
  have hn : ((graphAgentSystem w (walkProgram S)).look adv (fun j => (c j).1) i).node =
      if w.labelsVisible then some (w.nodeLabel (c i).1.1) else none := rfl
  rw [hv, ite_eq_left rfl] at hn
  have hc : (walkProgram S).compute w.D (c i).2
      ((graphAgentSystem w (walkProgram S)).look adv (fun j => (c j).1) i) =
      ((walkProgram S).zeroState, { (c i).1.2 with
          reg := (S.dec w.D (w.nodeLabel (c i).1.1) (w.G.degree (c i).1.1)
          (arrAt w (c i).1.1) (c i).1.2.reg).1 },
        walkAct (w.G.degree (c i).1.1) (S.dec w.D (w.nodeLabel (c i).1.1) (w.G.degree (c i).1.1)
          (arrAt w (c i).1.1) (c i).1.2.reg).2) := by
    show walkCompute S w.D _ _ _ _ = _
    rw [hn]
    rfl
  unfold xOf step
  simp only [hi, ite_true]
  simp only [GraphAgentProgram.toAlgorithm, GraphAgentProgram.computeFixed, hc]
  rcases hd : S.dec w.D (w.nodeLabel (c i).1.1) (w.G.degree (c i).1.1) (arrAt w (c i).1.1)
    (c i).1.2.reg with ⟨r, o⟩
  refine Eq.trans ?_ (step_eq S w _ _ _ _ hd).symm
  rcases o with _ | p
  · rfl
  · by_cases hp : p.val < w.G.degree (c i).1.1
    · simp only [walkAct, walkTo, hp, ↓reduceIte]
      exact Prod.ext (ite_eq_left hp) rfl
    · simp only [walkAct, walkTo, hp, ↓reduceIte]
      rfl

/-- The hunter, as an agent index. -/
def i0 (S : Walker) : Fin (walkProgram S).agents := ⟨0, (walkProgram S).hagents⟩

open MobilityMatters.Common MobilityMatters.Graphs.AgentsRound in
/-- With visible labels, a fault-free synchronous run from the initial configuration is the
walk. -/
theorem run_vis {S : Walker} {w : GraphAgentInstance} {h : (walkProgram S).agents = w.team}
    (e : RelaxedExecution (graphAgentSystem w (walkProgram S)) ((walkProgram S).toAlgorithm w))
    (hfol : NoFaults e) (hs : Schedule.IsFSync e.sched)
    (h0 : e.conf 0 = parts_labelled_firstHit.initialConf w (walkProgram S) h)
    (hv : w.labelsVisible = true) :
    ∀ t, xOf (e.conf t) (i0 S) = S.run w t
  | 0 => by rw [h0]; rfl
  | t + 1 => by
    have hc : e.conf (t + 1) = step (graphAgentSystem w (walkProgram S))
        ((walkProgram S).toAlgorithm w) (e.sched t) (e.adv t) (e.conf t) := funext (hfol t)
    rw [hc, step_vis hv _ _ _ _ (by rw [hs t]; exact Set.mem_univ _), run_vis e hfol hs h0 hv t]
    exact (Function.iterate_succ_apply' (S.step w) t _).symm

/-- **A hit of the walk solves the instance at cost `C`**: on an admitted instance `(w, C)`, a
walker whose walk hits the treasure within `C` traversals, with a bounded register, solves the
labelled instance and has the cost bound `C` (`CostBound`). -/
theorem walk_solves (S : Walker) (w : GraphAgentInstance × ℕ)
    (hw : model_advice_hunt.admits (walkAlgo S) w) (hS : S.Hits w.1 w.2) :
    model_advice_hunt.Solves (walkAlgo S) w := by
  obtain ⟨hteam, hinst⟩ := hw
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hv, -⟩ := hinst
  obtain ⟨⟨B, hB⟩, j, hj, hcost⟩ := hS
  have h : (walkAlgorithm S).program.agents = w.1.team := hteam.symm
  refine ⟨?_, h, fun e he => ⟨j, ?_⟩⟩
  · change Compose.Parts.graphTask parts_labelled_firstHit axes_labelled (walkAlgorithm S) w.1
      (fun e => treasureHuntRead e)
    refine ⟨h, ⟨fun _ => walkProgram_silent S, ⟨Nat.size B, ?_⟩⟩, fun _ => hteam,
      fun hx => absurd (hx : GraphAgentFamily.treasureHunt = GraphAgentFamily.rendezvous)
        (by decide), fun h' e hs h0 hok => ⟨j, ?_⟩⟩
    · rintro _ ⟨r, ⟨h', e, t, i, hs, h0, hok, -, -, rfl⟩, rfl⟩
      have hi : i = i0 S :=
        Fin.ext (by have := i.isLt; change i.val < 1 at this; change i.val = 0; omega)
      subst hi
      show Nat.size _ ≤ _
      refine Nat.size_le_size ?_
      rw [show (e.conf t (i0 S)).1.2.reg = (S.run w.1 t).2 from
        congrArg Prod.snd (run_vis e hok.1 hs h0 hv t)]
      exact hB t
    · exact (congrArg Prod.fst (run_vis e hok.1 hs h0 hv j)).trans hj
  · obtain ⟨hs, h0, hok⟩ := he
    have hw : hunterWalk e = fun t => (S.run w.1 t).1 :=
      funext fun t => congrArg Prod.fst (run_vis e hok.1 hs h0 hv t)
    rw [hw]
    exact ⟨hj, hcost⟩

end MobilityMatters.Survey.TreasureHunt.AdviceWalk
