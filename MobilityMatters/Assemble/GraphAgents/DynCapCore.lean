module

public import MobilityMatters.Assemble.GraphAgents.Core

@[expose] public section

/-! The capability engine type layer and system. These declarations read no axes and are shared verbatim by the legacy and parts-based engines. -/

namespace MobilityMatters.Assemble.GraphAgents

open MobilityMatters.Formalization
open MobilityMatters.Graphs.AgentsRound

/-- The **capabilities** of the agents of a dynamic variant, as its sources assume them. -/
structure DynCaps where
  /-- the agent sees which incident edges are present in the round -/
  sensing : Bool := false
  /-- the agent sees the lights of the agents at its neighbours through present edges -/
  hop1 : Bool := false
  /-- every agent receives the packet of every agent of the team -/
  global : Bool := false
  /-- on a ring, the agent sees the weak multiplicity of every node and the present edges -/
  ring : Bool := false
  /-- **chirality** (11 Nov 2026): the agents agree on the clockwise direction of the ring; the
  instance's ports are consistent (`PortsChiral`): leaving by the port `0` an agent enters by the
  port `1`, and conversely, at every node -/
  chiral : Bool := false
  deriving DecidableEq, Repr

/-- What an agent tells the others under global communication: its light, the lights at its node,
and what it senses there (when it senses anything). -/
structure CapPacket (Mem : Type) (D : ℕ) where
  own : Mem
  here : Multiset Mem
  present : Fin D → Bool
  nbr : Fin D → Multiset Mem

/-- **The view of an agent with capabilities**: the uniform view of the static engine and the
four capability fields. -/
structure CapView (Mem : Type) (D : ℕ) where
  base : GraphUniformView Mem (Fin D) ℕ ℕ
  present : Fin D → Bool
  nbr : Fin D → Multiset Mem
  global : Multiset (CapPacket Mem D)
  ring : List (ℕ × Bool)

/-- **A program with capabilities**: as `GraphUniformProgram`, its *Compute* reading a `CapView`. -/
structure CapProgram where
  states : ℕ
  hstates : 1 ≤ states
  dataStates : ℕ
  hdata : 1 ≤ dataStates
  usesReg : Bool := false
  init : Fin states
  initLight : ∀ D, GraphAgentMem dataStates D (RegType usesReg)
  compute : ∀ D, Fin states → CapView (GraphAgentMem dataStates D (RegType usesReg)) D →
    Fin states × GraphAgentMem dataStates D (RegType usesReg) × AgentAct (Fin D)

/-- The light of the agents of a program with capabilities. -/
abbrev CapProgram.Mem (u : CapProgram) (D : ℕ) : Type :=
  GraphAgentMem u.dataStates D (RegType u.usesReg)

/-- **A uniform program is a program with capabilities** that reads none of them. -/
def CapProgram.ofUniform (u : GraphUniformProgram) : CapProgram where
  states := u.states
  hstates := u.hstates
  dataStates := u.dataStates
  hdata := u.hdata
  usesReg := u.usesReg
  init := u.init
  initLight := u.initLight
  compute := fun D s v => u.compute D s v.base

/-! ## The engine -/

section engine

variable (caps : DynCaps) (w : GraphAgentInstance)

/-- **The move on a dynamic graph**: through a valid port whose edge is present in the round's
graph `G`; otherwise the agent stays. -/
noncomputable def capMove (G : SimpleGraph (Fin w.n)) (v : Fin w.n) (a : AgentAct (Fin w.D)) :
    Fin w.n := by
  classical
  exact match a with
    | .leave q => if q.val < w.G.degree v ∧ G.Adj v (w.G.nbr v q) then w.G.nbr v q else v
    | _ => v

/-- The edge through the port `q` of `v` is present in `G` (a valid port). -/
noncomputable def portPresent (G : SimpleGraph (Fin w.n)) (v : Fin w.n) (q : Fin w.D) : Bool := by
  classical
  exact decide (q.val < w.G.degree v ∧ G.Adj v (w.G.nbr v q))

/-- One step of the walk round a ring: from the node `x`, leaving by the port `p`, to the next node
and the port to leave it by (the port other than the one entered by). -/
noncomputable def ringStep (x : Fin w.n) (p : ℕ) : Fin w.n × ℕ :=
  if h : p < w.D then (w.G.nbr x ⟨p, h⟩, if (w.G.rev x ⟨p, h⟩).val = 0 then 1 else 0) else (x, p)

/-- The walk round a ring from `v`, out of its port `0`. -/
noncomputable def ringWalk (v : Fin w.n) : ℕ → Fin w.n × ℕ
  | 0 => (v, 0)
  | d + 1 => ringStep w (ringWalk v d).1 (ringWalk v d).2

variable {k : ℕ} {M : Type}

/-- The agents at a node. -/
def capAgentsAt (c : Fin k → Fin w.n × M) (v : Fin w.n) : Finset (Fin k) := by
  classical
  exact Finset.univ.filter fun a => (c a).1 = v

/-- The lights at a node, but the agent's own. -/
def capLightsAt (c : Fin k → Fin w.n × M) (v : Fin w.n) (i : Fin k) : Multiset M := by
  classical
  exact ((capAgentsAt w c v).filter fun a => a ≠ i).val.map fun a => (c a).2

/-- **The view of agent `i`** with the capabilities `caps`, in the round whose graph is `G`. -/
noncomputable def capLook {d : ℕ} {R : Type} (G : SimpleGraph (Fin w.n)) (board : Fin w.n → ℕ)
    (c : Fin k → Fin w.n × GraphAgentMem d w.D R) (i : Fin k) :
    CapView (GraphAgentMem d w.D R) w.D := by
  classical
  exact
    let v := (c i).1
    let present := fun (x : Fin w.n) (q : Fin w.D) => caps.sensing && portPresent w G x q
    let nbr := fun (x : Fin w.n) (q : Fin w.D) =>
      if caps.hop1 && portPresent w G x q then
        (capAgentsAt w c (w.G.nbr x q)).val.map fun a => (c a).2
      else 0
    { base :=
        { entry := (c i).2.mem.entry
        , degree := w.G.degree v
        , arrival := w.G.rev v
        , own := (c i).2
        , others := capLightsAt w c v i
        , board := board v
        , extra := (capAgentsAt w c v).card }
    , present := present v
    , nbr := nbr v
    , global := if caps.global then
        Finset.univ.val.map fun j =>
          ⟨(c j).2, capLightsAt w c (c j).1 j, present (c j).1, nbr (c j).1⟩
      else 0
    , ring := if caps.ring then
        (List.range (w.n - 1)).map fun d =>
          (min 2 (capAgentsAt w c (ringWalk w v (d + 1)).1).card,
            decide (G.Adj (ringWalk w v d).1 (ringWalk w v (d + 1)).1))
      else [] }

end engine

/-- **The system of the agents with capabilities** on the dynamic graph of the instance, for the
program `u` run by a team of `k`. -/
noncomputable def capSystem (caps : DynCaps) (w : GraphAgentInstance) (u : CapProgram) (k : ℕ) :
    Common.System (Fin k) where
  Pos := Fin w.n
  Light := u.Mem w.D
  Snap := CapView (u.Mem w.D) w.D
  Act := AgentAct (Fin w.D)
  Adv := AgentEnv (Fin w.n) ℕ (SimpleGraph (Fin w.n))
  look := fun env c i => capLook caps w env.extra env.board c i
  move := fun env c i a => capMove w env.extra (c i).1 a

/-- The **algorithm** of a program with capabilities (the label of its light is the instance's). -/
def CapProgram.toAlgorithm (caps : DynCaps) (u : CapProgram) (w : GraphAgentInstance) (k : ℕ) :
    Common.Algorithm (capSystem caps w u k) (Fin u.states) where
  init := u.init
  initLight := u.initLight w.D
  compute := fun s v =>
    let out := u.compute w.D s v
    (out.1, { out.2.1 with label := v.base.own.label }, out.2.2)

/-- A **run** of the team of the instance. -/
abbrev CapRun (caps : DynCaps) (u : CapProgram) (w : GraphAgentInstance) :=
  Common.RelaxedExecution (capSystem caps w u w.team) (u.toAlgorithm caps w w.team)

/-- **Dispersed from the round `r` on**: the agents are on pairwise distinct nodes and stay. -/
def CapRun.DispersedFrom {caps : DynCaps} {u : CapProgram} {w : GraphAgentInstance}
    (e : CapRun caps u w) (r : ℕ) : Prop :=
  Function.Injective (fun i => (e.conf r i).1.1) ∧ ∀ t ≥ r, ∀ i, (e.conf t i).1.1 = (e.conf r i).1.1

/-- The view with every label erased (the agent's, the co-located agents', the neighbours', the
packets'). -/
def CapView.eraseLabels {d D : ℕ} {R : Type} (v : CapView (GraphAgentMem d D R) D) :
    CapView (GraphAgentMem d D R) D where
  base := { v.base with own := eraseLabelLight v.base.own,
                        others := v.base.others.map eraseLabelLight }
  present := v.present
  nbr := fun q => (v.nbr q).map eraseLabelLight
  global := v.global.map fun p =>
    ⟨eraseLabelLight p.own, p.here.map eraseLabelLight, p.present,
      fun q => (p.nbr q).map eraseLabelLight⟩
  ring := v.ring

/-- **A label-blind program**: its *Compute* does not depend on the labels it sees (up to the label
of its new light, which the engine resets). -/
def CapProgram.LabelBlind (u : CapProgram) : Prop :=
  ∀ D s v, (u.compute D s v).1 = (u.compute D s v.eraseLabels).1 ∧
    eraseLabelLight (u.compute D s v).2.1 = eraseLabelLight (u.compute D s v.eraseLabels).2.1 ∧
    (u.compute D s v).2.2 = (u.compute D s v.eraseLabels).2.2

open Classical in
/-- The bits of an identifier, charged to a program that reads labels. -/
noncomputable def capLabelCharge (u : CapProgram) (w : GraphAgentInstance) : ℕ :=
  if u.LabelBlind then 0 else Nat.clog 2 w.team

/-- The label charge of any program with capabilities on any instance is at most `Nat.clog 2 w.team`, the number of bits of an identifier: it is `0` for a label-blind program and exactly that bound otherwise. -/
theorem capLabelCharge_le (u : CapProgram) (w : GraphAgentInstance) :
    capLabelCharge u w ≤ Nat.clog 2 w.team := by
  unfold capLabelCharge
  split_ifs <;> simp

/-! ## Chirality -/

/-- **The ports of the instance are chiral**: at every node, leaving by the port `q` the agent
enters the neighbour by the port `1 - q`, so the port `0` leads the same way round a ring at every
node (the agents agree on the clockwise direction). -/
def PortsChiral (w : GraphAgentInstance) : Prop :=
  ∀ v (q : Fin w.D), q.val < w.G.degree v → (w.G.rev v q).val + q.val = 1


end MobilityMatters.Assemble.GraphAgents
