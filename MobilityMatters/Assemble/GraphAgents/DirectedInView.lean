module

public import MobilityMatters.Assemble.GraphAgents.Directed

@[expose] public section

/-!
# Incoming 1-hop communication on directed graphs

[Italiano2022Directed] §2, “Communication Model” and “Time Cycle” (p. 4), lets
robots at either end of an arc read one another's memory. Algorithm 3 (p. 13)
uses this to send a Broadcast along an arc and a Request back across it.

| Source | Lean name | Status |
| --- | --- | --- |
| §2, 1-hop communication across an arc | `InView.view`, `composeDirectedInView` | DEFINED |
| §2, reading a sender's register at the head of its arc | `InView.readsIncoming_iff` | PROVED |
| Algorithm 3, line 6, delivery on task #3's four-cycle | `InView.broadcast_delivered` | PROVED (sanity check) |

Messages are values encoded in a sender's register before the receive round.
Robot labels can identify senders and addressed recipients. The incoming
component gives one multiset of label/register pairs per *occupied* in-neighbour
(a node holding a robot with an arc into the receiver's node), each such node
once. In-neighbours holding no robot contribute nothing
(`InView.incoming_eq_zero_of_unoccupied`), so the view reveals neither the
in-degree nor parallel arcs: communication in §2 is between robots. It exposes no
node identifiers, ordering of in-neighbours, or additional movement ports.

As in the main directed engine (engine finding GA-dir-mem, task #363), the
solving predicate of `composeDirectedInView` also asks for a register bound
(`InView.MemBound`); `InView.memBound_of_le` gives one from a bound on the
register values.
-/

namespace MobilityMatters.Assemble.DirectedAgents

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents (GraphAgentAxes GraphAgentGoal axesToAssumptions)

/-- The outgoing 1-hop view and the registers readable on the tails of incoming arcs. -/
structure DInView extends DView where
  incoming : Multiset (Multiset (ℕ × ℕ))

/-- An opt-in program with the same register and movement commands as `DProgram`. -/
structure DInProgram where
  init : ℕ
  step : DInView → ℕ × Option ℕ

namespace InView

/-- Each occupied in-neighbour of `v` (a node with an arc into `v` that holds a robot)
contributes the registers of the robots on it, once. Unoccupied in-neighbours and
parallel arcs are invisible. -/
noncomputable def incomingAgents (w : DInstance) (c : DConf w) (v : Fin w.n) :
    Multiset (Multiset (ℕ × ℕ)) := by
  classical
  exact (Finset.univ.filter fun u : Fin w.n =>
    (∃ p : Fin (w.G.deg u), w.G.head u p = v) ∧ agentsAt w c u none ≠ 0).val.map
      fun u => agentsAt w c u none

/-- The agent observes both ends of incident arcs, with the outgoing side indexed by out-port. -/
noncomputable def view (w : DInstance) (c : DConf w) (i : Fin w.team) : DInView :=
  ⟨DirectedAgents.view true w c i, incomingAgents w c (c i).1⟩

/-- An incoming register group comes from the tail of an arc ending at the receiving node. -/
theorem mem_incomingAgents_iff {w : DInstance} {c : DConf w} {v : Fin w.n}
    {registers : Multiset (ℕ × ℕ)} :
    registers ∈ incomingAgents w c v ↔
      ∃ u : Fin w.n, (∃ p : Fin (w.G.deg u), w.G.head u p = v) ∧ agentsAt w c u none ≠ 0 ∧
        agentsAt w c u none = registers := by
  classical
  simp only [incomingAgents, Multiset.mem_map, Finset.mem_val, Finset.mem_filter,
    Finset.mem_univ, true_and, and_assoc]

/-- Membership in the register group of a node: a labelled register `message` lies in `agentsAt w c u none` exactly when some robot `j` sits on `u` in `c` and `message` is the pair of its label and its register. -/
private theorem mem_tailAgents_iff {w : DInstance} {c : DConf w} {u : Fin w.n}
    {message : ℕ × ℕ} :
    message ∈ agentsAt w c u none ↔
      ∃ j, (c j).1 = u ∧ (w.labels j, (c j).2) = message := by
  classical
  simp [agentsAt]

/-- A receiver can read a labelled register on an incoming arc exactly when a robot on
one of the arc tails holds that register. -/
theorem readsIncoming_iff {w : DInstance} {c : DConf w} {i : Fin w.team} {message : ℕ × ℕ} :
    (∃ registers ∈ (view w c i).incoming, message ∈ registers) ↔
      ∃ j : Fin w.team, (∃ p : Fin (w.G.deg (c j).1), w.G.head (c j).1 p = (c i).1) ∧
        (w.labels j, (c j).2) = message := by
  constructor
  · rintro ⟨registers, hr, hm⟩
    obtain ⟨u, ⟨p, hp⟩, _, rfl⟩ := mem_incomingAgents_iff.mp hr
    obtain ⟨j, rfl, hj⟩ := mem_tailAgents_iff.mp hm
    exact ⟨j, ⟨p, hp⟩, hj⟩
  · rintro ⟨j, ⟨p, hp⟩, hj⟩
    have hm : message ∈ agentsAt w c (c j).1 none := mem_tailAgents_iff.mpr ⟨j, rfl, hj⟩
    exact ⟨agentsAt w c (c j).1 none,
      mem_incomingAgents_iff.mpr ⟨_, ⟨p, hp⟩, (fun h0 => by simp [h0] at hm), rfl⟩, hm⟩

/-- **No in-degree leak.** When no robot sits on an in-neighbour of `v`, the incoming
component is empty, whatever the number of arcs into `v`. -/
theorem incoming_eq_zero_of_unoccupied {w : DInstance} {c : DConf w} {v : Fin w.n}
    (h : ∀ j : Fin w.team, ¬ ∃ p : Fin (w.G.deg (c j).1), w.G.head (c j).1 p = v) :
    incomingAgents w c v = 0 := by
  refine Multiset.eq_zero_of_forall_notMem fun r hr => ?_
  obtain ⟨u, ⟨p, hp⟩, hne, rfl⟩ := mem_incomingAgents_iff.mp hr
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
  obtain ⟨j, hj, _⟩ := mem_tailAgents_iff.mp hx
  subst hj
  exact h j ⟨p, hp⟩

/-- A synchronous round reads the old configuration before applying the movement commands. -/
noncomputable def round (alg : DInProgram) (w : DInstance) (c : DConf w) : DConf w :=
  fun i =>
    let action := alg.step (view w c i)
    (moveBy w.G (c i).1 action.2, action.1)

/-- The run with incoming visibility. -/
noncomputable def run (alg : DInProgram) (w : DInstance) : ℕ → DConf w
  | 0 => fun i => (w.start i, alg.init)
  | t + 1 => round alg w (run alg w t)

/-- The robots occupy distinct nodes at round `t` and keep their positions thereafter. -/
def DispersedAt (alg : DInProgram) (w : DInstance) (t : ℕ) : Prop :=
  Function.Injective (fun i => (run alg w t i).1) ∧
    ∀ t' ≥ t, ∀ i, (run alg w t' i).1 = (run alg w t i).1

/-- The run is dispersed by round `T`. -/
def DTimeBound (alg : DInProgram) (w : DInstance) (T : ℕ) : Prop :=
  ∃ t ≤ T, DispersedAt alg w t

/-- The least time bound, or zero if dispersion is never reached. -/
noncomputable def dTime (alg : DInProgram) (w : DInstance) : ℕ := by
  classical
  exact if h : ∃ T, DTimeBound alg w T then Nat.find h else 0

/-- All registers in the run fit within `B` bits. -/
def MemBound (alg : DInProgram) (w : DInstance) (B : ℕ) : Prop :=
  ∀ t i, Nat.size (run alg w t i).2 ≤ B

/-- The least register bound (zero if unbounded), plus the charge for the robot's label. -/
noncomputable def dBits (alg : DInProgram) (w : DInstance) : ℕ := by
  classical
  exact (if h : ∃ B, MemBound alg w B then Nat.find h else 0) +
    Nat.clog 2 (w.team + w.team ^ 2)

/-- Run an outgoing-only 1-hop program in the incoming-view engine by projecting its old view. -/
def lift (alg : DProgram) : DInProgram where
  init := alg.init
  step v := alg.step v.toDView

@[simp] theorem run_lift (alg : DProgram) (w : DInstance) (t : ℕ) :
    run (lift alg) w t = DirectedAgents.run true alg w t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change round (lift alg) w (run (lift alg) w t) =
      DirectedAgents.round true alg w (DirectedAgents.run true alg w t)
    rw [ih]
    rfl

@[simp] theorem dispersedAt_lift (alg : DProgram) (w : DInstance) (t : ℕ) :
    DispersedAt (lift alg) w t ↔ DirectedAgents.DispersedAt true alg w t := by
  simp only [DispersedAt, DirectedAgents.DispersedAt, run_lift]

@[simp] theorem timeBound_lift (alg : DProgram) (w : DInstance) (T : ℕ) :
    DTimeBound (lift alg) w T ↔ DirectedAgents.DTimeBound true alg w T := by
  simp only [DTimeBound, DirectedAgents.DTimeBound, dispersedAt_lift]

@[simp] theorem dTime_lift (alg : DProgram) (w : DInstance) :
    dTime (lift alg) w = DirectedAgents.dTime true alg w := by
  have h : DTimeBound (lift alg) w = DirectedAgents.DTimeBound true alg w :=
    funext fun T => propext (timeBound_lift alg w T)
  rw [dTime, DirectedAgents.dTime, h]

/-- **A bound on the register values gives a register bound**: `Nat.size V` bits. -/
theorem memBound_of_le {alg : DInProgram} {w : DInstance} {V : ℕ}
    (h : ∀ t i, (run alg w t i).2 ≤ V) : MemBound alg w (Nat.size V) :=
  fun t i => Nat.size_le_size (h t i)

@[simp] theorem memBound_lift (alg : DProgram) (w : DInstance) (B : ℕ) :
    MemBound (lift alg) w B ↔ DirectedAgents.MemBound true alg w B := by
  simp only [MemBound, DirectedAgents.MemBound, run_lift]

@[simp] theorem dBits_lift (alg : DProgram) (w : DInstance) :
    dBits (lift alg) w = DirectedAgents.dBits true alg w := by
  have h : MemBound (lift alg) w = DirectedAgents.MemBound true alg w := by
    funext B
    simp only [MemBound, DirectedAgents.MemBound, run_lift]
  rw [dBits, DirectedAgents.dBits, h]

/-- Three robots with labels 0, 1, 2 on the directed cycle 0 → 1 → 2 → 3 → 0. -/
abbrev broadcastCycle : DInstance where
  n := 4
  G := ⟨fun _ => 1, fun v _ => v + 1⟩
  team := 3
  hteam := by decide
  start _ := 0
  labels i := i.val

/-- The two configurations of task #3: robot 1 is either on the source node 0 or at node 3. -/
def broadcastConf (sent : Bool) (m : Fin 3 → ℕ) : DConf broadcastCycle :=
  fun j => (if j = 2 then 1 else if sent = false ∧ j = 1 then 3 else 0, m j)

/-- A receiver records whether it read the specified label and payload from an incoming arc. -/
noncomputable def broadcastProbe (payload : ℕ) : DInProgram := by
  classical
  exact ⟨0, fun v => (if ∃ registers ∈ v.incoming, (1, payload) ∈ registers then 1 else 0, none)⟩

/-- On the four-cycle of task #3's `broadcast_not_delivered`, robot 2 at node 1
receives robot 1's register from node 0 when robots 0 and 1 are co-located there.
With robot 1 on node 3 it does not receive that packet. Both configurations
have the same registers, and the receiver stays on node 1 in both rounds. -/
theorem broadcast_delivered (m : Fin 3 → ℕ) :
    round (broadcastProbe (m 1)) broadcastCycle (broadcastConf true m) 2 = (1, 1) ∧
    round (broadcastProbe (m 1)) broadcastCycle (broadcastConf false m) 2 = (1, 0) := by
  classical
  have received : ∃ registers ∈ (view broadcastCycle (broadcastConf true m) 2).incoming,
      (1, m 1) ∈ registers := readsIncoming_iff.mpr ⟨1, ⟨0, rfl⟩, rfl⟩
  have absent : ¬ ∃ registers ∈ (view broadcastCycle (broadcastConf false m) 2).incoming,
      (1, m 1) ∈ registers := by
    intro h
    obtain ⟨j, ⟨p, hp⟩, hj⟩ := readsIncoming_iff.mp h
    have hj1 : j = (1 : Fin 3) := Fin.ext (congrArg Prod.fst hj)
    subst j
    exact (by decide : (3 : Fin 4) + 1 ≠ 1) hp
  exact ⟨by simp [round, broadcastProbe, received, moveBy, broadcastConf],
    by simp [round, broadcastProbe, absent, moveBy, broadcastConf]⟩

end InView

/-- Opt in to incoming visibility for 1-hop dispersion. Local communication uses the
existing directed model. -/
noncomputable def composeDirectedInView (axes : GraphAgentAxes) (goal : GraphAgentGoal)
    (communication : GraphAgents.Assumptions.Model.Communication.Meaning) : Model :=
  if communication.hHop then {
    assumptions := axesToAssumptions axes goal
    World := DInstance
    Algo := DInProgram
    goal alg w := (∃ t, InView.DispersedAt alg w t) ∧ ∃ B, InView.MemBound alg w B
    Solves alg w := (∃ t, InView.DispersedAt alg w t) ∧ ∃ B, InView.MemBound alg w B
    team w := w.team
    size w := w.n
    edges w := w.G.arcs
    degree w := w.G.maxOut
    diameter w := w.G.diameter
    agents _ := 0
    colours _ := 0
    bits alg w := InView.dBits alg w
    time alg w := InView.dTime alg w
    admits _ w := InstanceOk w
    timeBounded alg w := ∃ T, InView.DTimeBound alg w T
    teamAt _ w := w.team
  } else composeDirected axes goal communication

/-- When the communication meaning is not 1-hop (`communication.hHop = false`), `composeDirectedInView` is the same model as `composeDirected` with the same axes, goal and communication: incoming visibility is only added in the 1-hop case. -/
theorem composeDirectedInView_of_local (axes : GraphAgentAxes) (goal : GraphAgentGoal)
    (communication : GraphAgents.Assumptions.Model.Communication.Meaning)
    (h : communication.hHop = false) :
    composeDirectedInView axes goal communication = composeDirected axes goal communication := by
  simp [composeDirectedInView, h]

end MobilityMatters.Assemble.DirectedAgents
