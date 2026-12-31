module

public import MobilityMatters.Graphs.AgentsRound
public import MobilityMatters.Theorems.DispersionRingInvisible

@[expose] public section

/-!
# Terminated agents that the others cannot see (graph-agent finding E2, hub task #778)

Additive: no existing model, field or declaration changes.

**The finding** (audit #196, engine finding E2). The view of the graph-agent engine
(`Graphs/AgentsRound.agentSystem`, field `others`) carries the light of **every** co-located
agent in **every** round, and the agent memory (`AgentMemory`) has no status field: an agent
that has terminated (`AgentAct.terminate`) stays where it is and stays **visible**.

**The sources.** [Das2021MemoryOptimal] §3.2 p.4: "Recall that a robot cannot distinguish
between an empty node and a node with a terminated robot" (for every robot, every node and
every round; this is why the settled robots of its algorithm stay active), and §2 p.3: a robot
"cannot 'see' the other robots that may be present at the same node. The only way it can detect
the presence of other robots is by receiving messages". [Molla2019Randomness] §2 p.7: the
robots terminate, i.e. stop for good. So in the sources a terminated agent is **invisible**:
this is the model `M_inv` of `Theorems/DispersionRingInvisible.lean`, not the model `M_vis` of
`Theorems/DispersionRingVisible.lean` (presence bit), and the open question on rings
(audit #196, row R9) has different answers in the two (`M_vis`: solvable with `O(1)` bits;
`M_inv`: the impossibility of `DispersionRingInvisible`).

**What this file gives.**

* `hideTerminated dead s`: the snapshot `s` with the co-located agents whose memory satisfies
  `dead` removed from `others`. Termination is a state of the **program** (the engine records
  none), so `dead` is the program's predicate "this memory is a terminated state".
* `invisibleSystem G perceive dead`: the system `agentSystem G perceive` with that view (moves
  unchanged). With it a terminated agent is indistinguishable from an empty node.
* A **separating execution** (`twoNodes`, `cfgHere`, `cfgThere`): two agents on two nodes;
  agent `1` has terminated, at agent `0`'s node or at the other node. Agent `0`'s views differ
  in the engine (`engine_separates`) and are equal in `invisibleSystem` (`invisible_same_view`),
  so every program acts the same in both.
* **The older reading recovered on its subcase**: when no other agent at the node is
  terminated, the two views agree (`invisible_look_eq_of_no_dead`), in particular for the
  predicate `⊥` (no terminated state, `invisible_look_eq_bot`); the moves always agree.
* **Bridge to the source's specialised model**: for a configuration of
  `DispersionRingInvisible` (`Cfg`, its `dead` flag), the agents the hidden view shows are
  exactly those its `view` lists (`shown_eq_view_filter`), and its `view` is the map of the
  hidden view over them (`view_eq_shown`) (that model has coins and the engine has none,
  audit #196 E1, so the coins are carried along unchanged).

**Affected builders.** Every graph-agent builder that reads the co-located lights:
`agentSystem` and the labelled systems of `Graphs/AgentsRound.lean`, and the uniform view of
`Assemble/GraphAgents/Core.lean` used by `Compose.composeTCounted` / `composeU`. The variant
named by the audit, dispersion / anonymous-randomized, has **no generated model** (#196 E1), so
no generated model is changed here; wiring needs coordinated generator scope.

| item | Lean | status |
|---|---|---|
| invisible terminated agents | `hideTerminated`, `invisibleSystem` | DEFINED |
| what the hidden view shows | `invisible_look_others`, `shown_iff` | PROVED |
| separating execution | `engine_separates`, `invisible_same_view` | PROVED |
| older reading on its subcase (no terminated co-located agent) | `invisible_look_eq_of_no_dead`, `invisible_look_eq_bot`, `invisible_move` | PROVED |
| bridge to `DispersionRingInvisible.view` | `shown_eq_view_filter`, `view_eq_shown` | PROVED |
| dispersion / anonymous-randomized rows | none | NOT STATED (no model, #196 E1; nothing booked) |
-/

namespace MobilityMatters.Assemble.GraphAgents.TerminatedVisibility

open MobilityMatters.Common MobilityMatters.Graphs.AgentsRound
open Classical

noncomputable section

/-! ## Hiding the terminated agents -/

/-- The snapshot `s` with the co-located agents whose memory is a terminated state (`dead`)
removed: they are not in `others`, as an empty node. -/
def hideTerminated {ι Mem P W E : Type*} (dead : Mem → Prop) (s : AgentSnap ι Mem P W E) :
    AgentSnap ι Mem P W E :=
  { s with others := fun a => (s.others a).bind fun m => if dead m then none else some m }

/-- Two snapshots with the same fields are equal. -/
theorem snap_eq {ι Mem P W E : Type*} {s t : AgentSnap ι Mem P W E} (h1 : s.entry = t.entry)
    (h2 : s.degree = t.degree) (h3 : s.arrival = t.arrival) (h4 : s.own = t.own)
    (h5 : s.others = t.others) (h6 : s.board = t.board) (h7 : s.extra = t.extra)
    (h8 : s.node = t.node) : s = t := by
  cases s; cases t
  simp only at h1 h2 h3 h4 h5 h6 h7 h8
  subst h1 h2 h3 h4 h5 h6 h7 h8
  rfl

/-- Hiding changes nothing when none of the agents shown is terminated. -/
theorem hideTerminated_of_none_dead {ι Mem P W E : Type*} (dead : Mem → Prop)
    (s : AgentSnap ι Mem P W E) (h : ∀ a m, s.others a = some m → ¬ dead m) :
    hideTerminated dead s = s := by
  apply snap_eq <;> try rfl
  funext a
  show (s.others a).bind _ = s.others a
  cases hs : s.others a with
  | none => rfl
  | some m => simp [h a m hs]

/-- **The system with invisible terminated agents**: `agentSystem G perceive`, where the view
does not show the co-located agents whose memory satisfies `dead`. -/
def invisibleSystem {V : Type*} {D : ℕ} {ι M W E X : Type*} (G : PortGraph V D)
    (perceive : X → (ι → V × AgentMemory M (Fin D)) → ι → E)
    (dead : AgentMemory M (Fin D) → Prop) : Common.System ι :=
  { Pos := V
    Light := AgentMemory M (Fin D)
    Snap := AgentSnap ι (AgentMemory M (Fin D)) (Fin D) W E
    Act := AgentAct (Fin D)
    Adv := AgentEnv V W X
    look := fun env c i => hideTerminated dead ((agentSystem G perceive).look env c i)
    move := fun env c i a => (agentSystem G perceive).move env c i a }

section General

variable {V : Type*} {D : ℕ} {ι M W E X : Type*} (G : PortGraph V D)
  (perceive : X → (ι → V × AgentMemory M (Fin D)) → ι → E)
  (dead : AgentMemory M (Fin D) → Prop)

/-- The engine's view of the co-located agents. -/
theorem engine_look_others (env : AgentEnv V W X) (c : ι → V × AgentMemory M (Fin D))
    (i a : ι) :
    ((agentSystem G perceive).look env c i).others a =
      if a = i then none else if (c a).1 = (c i).1 then some (c a).2 else none := rfl

/-- The hidden view is the engine's view with the terminated agents removed. -/
theorem invisible_look_eq (env : AgentEnv V W X) (c : ι → V × AgentMemory M (Fin D)) (i : ι) :
    (invisibleSystem G perceive dead).look env c i =
      hideTerminated dead ((agentSystem G perceive).look env c i) := rfl

/-- The moves are the engine's. -/
theorem invisible_move (env : AgentEnv V W X) (c : ι → V × AgentMemory M (Fin D)) (i : ι)
    (a : AgentAct (Fin D)) :
    (invisibleSystem G perceive dead).move env c i a = (agentSystem G perceive).move env c i a :=
  rfl

/-- **What the hidden view shows**: the other agents at the node that are not terminated. -/
theorem invisible_look_others (env : AgentEnv V W X) (c : ι → V × AgentMemory M (Fin D))
    (i a : ι) :
    ((invisibleSystem G perceive dead).look env c i).others a =
      if a = i then none
      else if (c a).1 = (c i).1 ∧ ¬ dead (c a).2 then some (c a).2 else none := by
  show (((agentSystem G perceive).look env c i).others a).bind _ = _
  rw [engine_look_others]
  by_cases h1 : a = i <;> by_cases h2 : (c a).1 = (c i).1 <;> by_cases h3 : dead (c a).2 <;>
    simp [h1, h2, h3]

/-- An agent is shown exactly when it is another agent, at the node, not terminated. -/
theorem shown_iff (env : AgentEnv V W X) (c : ι → V × AgentMemory M (Fin D)) (i j : ι) :
    ((invisibleSystem G perceive dead).look env c i).others j ≠ none ↔
      (j ≠ i ∧ ¬ dead (c j).2 ∧ (c j).1 = (c i).1) := by
  rw [invisible_look_others]
  by_cases h1 : j = i <;> by_cases h2 : (c j).1 = (c i).1 <;> by_cases h3 : dead (c j).2 <;>
    simp [h1, h2, h3]

/-- **The older reading on its subcase**: when no other agent at the node of `i` is
terminated, the hidden view is the engine's. -/
theorem invisible_look_eq_of_no_dead (env : AgentEnv V W X) (c : ι → V × AgentMemory M (Fin D))
    (i : ι) (h : ∀ a, a ≠ i → (c a).1 = (c i).1 → ¬ dead (c a).2) :
    (invisibleSystem G perceive dead).look env c i = (agentSystem G perceive).look env c i := by
  rw [invisible_look_eq]
  apply hideTerminated_of_none_dead
  intro a m hm
  rw [engine_look_others] at hm
  split_ifs at hm with h1 h2
  all_goals first
    | (simp at hm; done)
    | (simp only [Option.some.injEq] at hm; subst hm; exact h a h1 h2)

/-- With no terminated state the two systems have the same views. -/
theorem invisible_look_eq_bot (env : AgentEnv V W X) (c : ι → V × AgentMemory M (Fin D))
    (i : ι) :
    (invisibleSystem G perceive (fun _ => False)).look env c i =
      (agentSystem G perceive).look env c i :=
  invisible_look_eq_of_no_dead G perceive _ env c i fun _ _ _ h => h

end General

/-! ## A separating execution -/

/-- Two nodes and no edges. -/
def twoNodes : PortGraph Bool 0 where
  degree := fun _ => 0
  degree_le := fun _ => le_rfl
  nbr := fun v _ => v
  nbr_inj := fun _ p => absurd p.2 (Nat.not_lt_zero _)
  rev := fun _ p => p
  rev_valid := fun _ p => absurd p.2 (Nat.not_lt_zero _)
  rev_spec := fun _ p => absurd p.2 (Nat.not_lt_zero _)

/-- The agents perceive nothing besides the port view. -/
def noExtra : Unit → (Fin 2 → Bool × AgentMemory Bool (Fin 0)) → Fin 2 → Unit :=
  fun _ _ _ => ()

/-- The terminated states: the data bit is set. -/
def deadBit (m : AgentMemory Bool (Fin 0)) : Prop := m.data = true

/-- The environment: blank whiteboards. -/
def blankEnv : AgentEnv Bool Unit Unit := ⟨fun _ => (), ()⟩

/-- Agent `0` active at node `false`; agent `1` terminated at the **same** node. -/
def cfgHere : Fin 2 → Bool × AgentMemory Bool (Fin 0) :=
  fun a => if a = 0 then (false, ⟨none, false⟩) else (false, ⟨none, true⟩)

/-- Agent `0` active at node `false`; agent `1` terminated at the **other** node: agent `0`'s
node is empty. -/
def cfgThere : Fin 2 → Bool × AgentMemory Bool (Fin 0) :=
  fun a => if a = 0 then (false, ⟨none, false⟩) else (true, ⟨none, true⟩)

/-- In the engine agent `0` sees the terminated agent `1`: the two views differ. -/
theorem engine_separates :
    (agentSystem twoNodes noExtra).look blankEnv cfgHere 0 ≠
      (agentSystem twoNodes noExtra).look blankEnv cfgThere 0 := by
  intro h
  have h1 := congrArg (fun s : AgentSnap (Fin 2) (AgentMemory Bool (Fin 0)) (Fin 0) Unit Unit =>
    s.others 1) h
  simp only [engine_look_others, cfgHere, cfgThere] at h1
  simp at h1

/-- With invisible terminated agents, agent `0` has the same view in both configurations: a
node holding a terminated agent is indistinguishable from an empty node. -/
theorem invisible_same_view :
    (invisibleSystem twoNodes noExtra deadBit).look blankEnv cfgHere 0 =
      (invisibleSystem twoNodes noExtra deadBit).look blankEnv cfgThere 0 := by
  apply snap_eq <;> try rfl
  funext a
  rw [invisible_look_others, invisible_look_others]
  by_cases ha : a = 0 <;> simp [ha, cfgHere, cfgThere, deadBit]

/-! ## The bridge to the source's model `M_inv` -/

section Bridge

open MobilityMatters.Theorems.DispersionRingInvisible (Cfg)

variable {I Gn Q R : Type} [Fintype I] [DecidableEq I] [DecidableEq Gn] {D : ℕ} {M W E X : Type}
  (Gr : PortGraph Gn D) (perceive : X → (I → Gn × AgentMemory M (Fin D)) → I → E)
  (dead : AgentMemory M (Fin D) → Prop)

/-- The agents the hidden view shows are exactly the agents of the view of
`DispersionRingInvisible` (other, active, at the node), for an engine configuration with the
same positions and the same terminated agents. -/
theorem shown_eq_view_filter (env : AgentEnv Gn W X) (cfg : Cfg I Gn Q)
    (c : I → Gn × AgentMemory M (Fin D)) (hpos : ∀ j, (c j).1 = (cfg j).1)
    (hdead : ∀ j, dead (c j).2 ↔ (cfg j).2.dead = true) (i : I) :
    Finset.univ.filter (fun j => ((invisibleSystem Gr perceive dead).look env c i).others j ≠ none)
      = Finset.univ.filter (fun j => j ≠ i ∧ ¬ ((cfg j).2.dead = true) ∧ (cfg j).1 = (cfg i).1) := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, shown_iff, hpos, hdead]

/-- The view of `DispersionRingInvisible` lists the `(state, coin)` of the agents the hidden
view shows. -/
theorem view_eq_shown (env : AgentEnv Gn W X) (cfg : Cfg I Gn Q)
    (c : I → Gn × AgentMemory M (Fin D)) (hpos : ∀ j, (c j).1 = (cfg j).1)
    (hdead : ∀ j, dead (c j).2 ↔ (cfg j).2.dead = true) (ω : I → ℕ → R) (t : ℕ) (i : I) :
    MobilityMatters.Theorems.DispersionRingInvisible.view cfg ω t i =
      (Finset.univ.filter
          (fun j => ((invisibleSystem Gr perceive dead).look env c i).others j ≠ none)).val.map
        fun j => ((cfg j).2.state, ω j t) := by
  rw [shown_eq_view_filter Gr perceive dead env cfg c hpos hdead i]
  unfold MobilityMatters.Theorems.DispersionRingInvisible.view
  congr 2

end Bridge

end

end MobilityMatters.Assemble.GraphAgents.TerminatedVisibility
