module

public import MobilityMatters.Assemble.GraphAgents.Core

@[expose] public section

/-!
# The sources' port observation (graph-agent finding E4, hub task #780)

Additive: no existing model, field or declaration changes.

**The finding** (audit #196, engine finding E4). The view of the graph-agent engine
(`Graphs/AgentsRound.lean`, `AgentSnap`; `labelledAgentSystem`, uniform view
`GraphUniformView` / `collapseView` of `Assemble/GraphAgents/Core.lean`) is richer than the
sources' in two ways:

* (b) `arrival`, the reverse port of **every** incident edge, is shown **before** the move
  (`look ... arrival := G.rev (c i).1`); the engine needs it because a light changes only in
  the agent's own Compute, so the entry port has to be recorded one round early;
* (a) the **exact multiset** of the lights of all co-located agents is received for free.

**The sources.** [Das2021MemoryOptimal] §2 p.3: "When a robot moves from a node u to node v, it
is aware of the port through which it enter v" (every robot, every move: the entry port is known
*after* the move, and nothing about the other reverse ports); p.3: "When there is not enough
memory to receive all the messages, it receives only a subset of the messages" (which subset is
not said: read here as chosen by the adversary). [Molla2019Randomness] §2 p.6: the entry port
after the move, free bounded exchange (so (a) matches [M]). [Kshemkalyani2019Efficient] §2
p.4-5: the same entry-port model.

**What this file gives.**

* (b) `eraseArrival`, `recordEntry`, `sourceLift c`: the engine Compute of a *source* Compute
  `c`, which sees the view with the arrival ports erased; the engine's arrival ports are used
  only to write the entry port of the move into the new light (`recordEntry`), which is what the
  source gives on arrival. `SourceReading p`: the program is such a lift; `ofSource`.
  - the outputs of a lift for two arrival maps differ only in the recorded entry port
    (`sourceLift_state`, `sourceLift_act`, `sourceLift_eraseEntry`), and not at all unless the
    agent leaves (`sourceLift_not_leave`);
  - **engine honesty** (`engine_entry_honest`): in `labelledAgentSystem` (and so in
    `graphAgentSystem`), after a lifted agent leaves `x` by the port `p`, it is at
    `G.nbr x p` and its light holds the entry port `G.rev x p`, the port that leads back to `x`:
    exactly the source's knowledge after the move;
  - uniform builder bridge: `collapseView_eraseArrival`.
* (b) **separating execution** (`G₁`, `G₂`, `look₁`, `look₂`): two 3-node paths that differ
  only in the port of the middle node towards node `0`; an agent at node `0` has two engine views
  that differ only in `arrival` (`views_differ`, `erased_views_eq`). The engine program `peek`
  stays in `G₁` and moves to node `1` in `G₂` (`peek_separates`, `peek_positions`); every
  source-lifted Compute takes the same state, action, light up to the entry port and next
  position in both (`source_same_output`, `source_same_move`).
* (a) `receive S v` (the senders `S` only), `senders v`, `Admissible cap v S` (`S` a set of
  senders of size at least `min cap #senders`): the capped reception of [Das2021MemoryOptimal].
  The engine's full reception is admissible for every cap (`admissible_senders`,
  `receive_senders`), so a source upper bound (correct for every admissible reception) holds in
  the engine; the older reading is recovered on its subcase, at most `cap` senders: then every
  admissible reception is the full view (`receive_eq_of_le_cap`). Separation: three co-located
  agents and cap `1` admit two different receptions (`three_admissible`, `three_receptions_differ`).

**Source comparison.** Upper bounds of the sources transfer to the engine through the
embeddings (an algorithm of the source runs in the engine as `sourceLift`; its reception is one
admissible one). Lower bounds proved in the engine are stronger than the sources'. A source lower
bound may fail to transfer: of the source set, [Kshemkalyani2019Efficient] Thm 2.1 p.5 (`Ω(k)`
steps: k robots at one end of a line, some robot travels `k - 1` hops) uses no view and so is not
affected by E4; [Molla2019Randomness] Thm 7 p.17 rests on the port-access axiom (finding E5,
task #781), not on E4.

**Affected builders.** `labelledAgentSystem` / `agentSystem` (`Graphs/AgentsRound.lean`), and
through them `graphAgentSystem`, `collapseView` and every generated graph-agent model. The
variant named by the audit, dispersion / anonymous-randomized, has **no generated model**
(#196 E1), so no model changes here; wiring needs coordinated generator scope.

| item | Lean | status |
|---|---|---|
| source Compute lifted to the engine | `eraseArrival`, `recordEntry`, `sourceLift`, `SourceReading`, `ofSource` | DEFINED |
| arrival read only to record the entry | `sourceLift_state`, `sourceLift_act`, `sourceLift_eraseEntry`, `sourceLift_not_leave` | PROVED |
| entry port after the move ([DBS] §2 p.3) | `engine_entry_honest` | PROVED |
| uniform builder bridge | `collapseView_eraseArrival` | PROVED |
| separating execution (arrival ports) | `views_differ`, `erased_views_eq`, `peek_separates`, `peek_positions`, `source_same_output`, `source_same_move` | PROVED |
| capped reception ([DBS] §2 p.3) | `receive`, `senders`, `Admissible` | DEFINED |
| older reading on its subcase (≤ cap senders); full reception admissible | `receive_eq_of_le_cap`, `admissible_senders`, `receive_senders`, `receive_univ` | PROVED |
| separating execution (reception) | `three_admissible`, `three_receptions_differ` | PROVED |
| dispersion / anonymous-randomized rows (Molla_0, Das_1 upper bounds; Kshemkalyani lb; Molla lb) | none | NOT STATED (no model, #196 E1; nothing booked) |
-/

namespace MobilityMatters.Assemble.GraphAgents.PortObservation

open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents

/-! ## (b) The arrival ports -/

section Arrival

variable {ι Mem P W E : Type*}

/-- The view with the arrival ports erased (`id`): what a source agent sees before it moves. -/
def eraseArrival (v : AgentSnap ι Mem P W E) : AgentSnap ι Mem P W E :=
  { v with arrival := id }

@[simp] theorem eraseArrival_update (v : AgentSnap ι Mem P W E) (f : P → P) :
    eraseArrival { v with arrival := f } = eraseArrival v := rfl

/-- Erasing the arrival ports is idempotent: erasing an already erased view changes nothing. -/
theorem eraseArrival_idem (v : AgentSnap ι Mem P W E) :
    eraseArrival (eraseArrival v) = eraseArrival v := rfl

variable {M L : Type*} {R : Type}

/-- Write the entry port of the move into the new light: on `leave p`, the port `arr p`
through which the agent enters the neighbour; otherwise the light is unchanged. -/
def recordEntry (arr : P → P) : AgentAct P → AgentLight M P L R → AgentLight M P L R
  | .leave p, l => { l with mem := { l.mem with entry := some (arr p) } }
  | .stay, l => l
  | .terminate, l => l

/-- If the action `a` is not a `leave` (it is `stay` or `terminate`), `recordEntry` leaves the light `l` unchanged, whatever the arrival map `arr`. -/
theorem recordEntry_of_not_leave (arr : P → P) {a : AgentAct P} (h : ∀ p, a ≠ .leave p)
    (l : AgentLight M P L R) : recordEntry arr a l = l := by
  cases a with
  | leave p => exact absurd rfl (h p)
  | stay => rfl
  | terminate => rfl

/-- After `leave p`, the entry port recorded in the new light is `some (arr p)`, the arrival port of the chosen port `p`. -/
theorem recordEntry_leave (arr : P → P) (p : P) (l : AgentLight M P L R) :
    (recordEntry arr (.leave p) l).mem.entry = some (arr p) := rfl

/-- The light with its entry port forgotten. -/
def eraseEntry (l : AgentLight M P L R) : AgentLight M P L R :=
  { l with mem := { l.mem with entry := none } }

@[simp] theorem eraseEntry_recordEntry (arr : P → P) (a : AgentAct P) (l : AgentLight M P L R) :
    eraseEntry (recordEntry arr a l) = eraseEntry l := by
  cases a <;> rfl

/-- **The engine Compute of a source Compute** `c`: `c` sees the view without the arrival
ports; the engine's arrival ports only write the entry port of the move into the new light. -/
def sourceLift {S : Type*}
    (c : S → AgentSnap ι (AgentLight M P L R) P W E → S × AgentLight M P L R × AgentAct P)
    (s : S) (v : AgentSnap ι (AgentLight M P L R) P W E) : S × AgentLight M P L R × AgentAct P :=
  ((c s (eraseArrival v)).1, recordEntry v.arrival (c s (eraseArrival v)).2.2
    (c s (eraseArrival v)).2.1, (c s (eraseArrival v)).2.2)

variable {S : Type*}
    (c : S → AgentSnap ι (AgentLight M P L R) P W E → S × AgentLight M P L R × AgentAct P)
    (s : S) (v : AgentSnap ι (AgentLight M P L R) P W E) (f : P → P)

/-- The new state of a lift does not depend on the arrival ports. -/
theorem sourceLift_state : (sourceLift c s { v with arrival := f }).1 = (sourceLift c s v).1 :=
  rfl

/-- The action of a lift does not depend on the arrival ports. -/
theorem sourceLift_act :
    (sourceLift c s { v with arrival := f }).2.2 = (sourceLift c s v).2.2 := rfl

/-- The new light of a lift depends on the arrival ports only through its entry port. -/
theorem sourceLift_eraseEntry :
    eraseEntry (sourceLift c s { v with arrival := f }).2.1 =
      eraseEntry (sourceLift c s v).2.1 := by
  simp only [sourceLift, eraseEntry_recordEntry]
  rfl

/-- Unless the agent leaves, a lift does not read the arrival ports at all. -/
theorem sourceLift_not_leave (h : ∀ p, (c s (eraseArrival v)).2.2 ≠ .leave p) :
    sourceLift c s { v with arrival := f } = sourceLift c s v := by
  have e : eraseArrival { v with arrival := f } = eraseArrival v := rfl
  simp only [sourceLift, e, recordEntry_of_not_leave _ h]

end Arrival

/-- **A program that reads the sources' view**: its Compute is the lift of a Compute that does
not see the arrival ports. -/
def SourceReading (p : GraphAgentProgram) : Prop :=
  ∃ c : ∀ D, Fin p.states → AgentSnap (Fin p.agents) (p.Mem D) (Fin D) ℕ ℕ →
      Fin p.states × p.Mem D × AgentAct (Fin D),
    ∀ D, p.compute D = sourceLift (c D)

/-- The program `p` with the lift of the source Compute `c`. -/
def ofSource (p : GraphAgentProgram)
    (c : ∀ D, Fin p.states → AgentSnap (Fin p.agents) (p.Mem D) (Fin D) ℕ ℕ →
      Fin p.states × p.Mem D × AgentAct (Fin D)) : GraphAgentProgram :=
  { p with compute := fun D => sourceLift (c D) }

/-- The program `ofSource p c` is a source reading: its Compute is, for every degree bound `D`, the lift of `c D`. -/
theorem ofSource_sourceReading (p : GraphAgentProgram)
    (c : ∀ D, Fin p.states → AgentSnap (Fin p.agents) (p.Mem D) (Fin D) ℕ ℕ →
      Fin p.states × p.Mem D × AgentAct (Fin D)) : SourceReading (ofSource p c) :=
  ⟨c, fun _ => rfl⟩

/-- **The uniform builder**: collapsing the erased view erases the arrival ports of the
collapsed view. -/
theorem collapseView_eraseArrival {k : ℕ} {Mem P W E : Type}
    (v : AgentSnap (Fin k) Mem P W E) :
    collapseView (eraseArrival v) = { collapseView v with arrival := id } := rfl

/-- **Engine honesty.** In the labelled system, when a lifted agent at `x` leaves by the port
`p`, it moves to `G.nbr x p`, its new light holds the entry port `G.rev x p`, and (for a valid
port) that port leads back to `x`: the source's "aware of the port through which it enter v"
([Das2021MemoryOptimal] §2 p.3), learnt after the move and nothing more. -/
theorem engine_entry_honest {V : Type*} {D : ℕ} {ι M W E X L : Type*} {R : Type} {S : Type*}
    (G : PortGraph V D) (perceive : X → (ι → V × AgentLight M (Fin D) L R) → ι → E)
    (nodeLabel : V → Option ℕ) (env : AgentEnv V W X)
    (c : ι → V × AgentLight M (Fin D) L R) (i : ι)
    (cmp : S → AgentSnap ι (AgentLight M (Fin D) L R) (Fin D) W E →
      S × AgentLight M (Fin D) L R × AgentAct (Fin D))
    (s : S) (p : Fin D)
    (h : (cmp s (eraseArrival ((labelledAgentSystem G perceive nodeLabel).look env c i))).2.2 =
      .leave p)
    (hp : p.val < G.degree (c i).1) :
    (sourceLift cmp s ((labelledAgentSystem G perceive nodeLabel).look env c i)).2.1.mem.entry =
        some (G.rev (c i).1 p) ∧
      ((labelledAgentSystem G perceive nodeLabel).move env c i
          (AgentAct.leave p : AgentAct (Fin D)) : V) = G.nbr (c i).1 p ∧
      G.nbr (G.nbr (c i).1 p) (G.rev (c i).1 p) = (c i).1 := by
  have key : ∀ (arr : Fin D → Fin D) (a : AgentAct (Fin D)) (l : AgentLight M (Fin D) L R),
      a = .leave p → (recordEntry arr a l).mem.entry = some (arr p) := by
    rintro arr a l rfl; rfl
  refine ⟨(key ((labelledAgentSystem G perceive nodeLabel).look env c i).arrival _ _ h).trans ?_,
    if_pos hp, G.rev_spec _ _ hp⟩
  exact congrArg some (if_pos hp)

/-! ## (b) A separating execution -/

/-- The degrees of the 3-node path `0 - 1 - 2`. -/
def pathDeg : Fin 3 → ℕ := ![1, 2, 1]

/-- The path with port `0` of node `1` towards node `0`. -/
def G₁ : PortGraph (Fin 3) 2 where
  degree := pathDeg
  degree_le := by decide
  nbr := ![![1, 1], ![0, 2], ![1, 1]]
  nbr_inj := by decide
  rev := ![![0, 0], ![0, 0], ![1, 0]]
  rev_valid := by decide
  rev_spec := by decide

/-- The same path with port `1` of node `1` towards node `0`. -/
def G₂ : PortGraph (Fin 3) 2 where
  degree := pathDeg
  degree_le := by decide
  nbr := ![![1, 1], ![2, 0], ![1, 1]]
  nbr_inj := by decide
  rev := ![![1, 0], ![0, 0], ![0, 0]]
  rev_valid := by decide
  rev_spec := by decide

/-- The light of the single agent: no entry port yet, no data. -/
def light0 : AgentLight Unit (Fin 2) Unit Unit := { mem := { entry := none, data := () }, label := () }

/-- One agent, at node `0`. -/
def cfg0 : Fin 1 → Fin 3 × AgentLight Unit (Fin 2) Unit Unit := fun _ => (0, light0)

/-- Nothing else perceived. -/
def perceive0 : Unit → (Fin 1 → Fin 3 × AgentLight Unit (Fin 2) Unit Unit) → Fin 1 → Unit :=
  fun _ _ _ => ()

/-- Empty whiteboards. -/
def env0 : AgentEnv (Fin 3) Unit Unit := ⟨fun _ => (), ()⟩

/-- The snapshots of the example. -/
abbrev Snap0 : Type := AgentSnap (Fin 1) (AgentLight Unit (Fin 2) Unit Unit) (Fin 2) Unit Unit

/-- The engine view of the agent in `G₁`. -/
noncomputable def look₁ : Snap0 := (labelledAgentSystem G₁ perceive0).look env0 cfg0 0

/-- The engine view of the agent in `G₂`. -/
noncomputable def look₂ : Snap0 := (labelledAgentSystem G₂ perceive0).look env0 cfg0 0

/-- In `G₁` the engine view `look₁` shows arrival port `0` for the port `0` of node `0`. -/
theorem look₁_arrival : look₁.arrival 0 = 0 := rfl

/-- In `G₂` the engine view `look₂` shows arrival port `1` for the port `0` of node `0`. -/
theorem look₂_arrival : look₂.arrival 0 = 1 := rfl

/-- The two engine views differ (in their arrival ports). -/
theorem views_differ : look₁ ≠ look₂ := by
  intro h
  have := congrArg (fun v : Snap0 => v.arrival 0) h
  simp only [look₁_arrival, look₂_arrival] at this
  exact absurd this (by decide)

/-- With the arrival ports erased, the two views are the same. -/
theorem erased_views_eq : eraseArrival look₁ = eraseArrival look₂ := rfl

/-- An engine program that reads a reverse port before moving: stay if the port back is `0`,
else leave by port `0`. -/
def peek : Unit → Snap0 → Unit × AgentLight Unit (Fin 2) Unit Unit × AgentAct (Fin 2) :=
  fun _ v => ((), v.own, if v.arrival 0 = 0 then .stay else .leave 0)

/-- `peek` acts differently on the two views. -/
theorem peek_separates : (peek () look₁).2.2 = .stay ∧ (peek () look₂).2.2 = .leave 0 := by
  refine ⟨?_, ?_⟩
  · simp only [peek, look₁_arrival, ite_true]
  · simp only [peek, look₂_arrival]
    rfl

/-- After the round, the `peek` agent is at node `0` in `G₁` and at node `1` in `G₂`. -/
theorem peek_positions :
    ((labelledAgentSystem G₁ perceive0).move env0 cfg0 0 (peek () look₁).2.2 : Fin 3) = (0 : Fin 3) ∧
      ((labelledAgentSystem G₂ perceive0).move env0 cfg0 0 (peek () look₂).2.2 : Fin 3) = (1 : Fin 3) := by
  rw [peek_separates.1, peek_separates.2]
  exact ⟨rfl, rfl⟩

/-- Every source-lifted Compute takes the same state, action and light up to the entry port
on the two views. -/
theorem source_same_output {S : Type*}
    (cmp : S → Snap0 → S × AgentLight Unit (Fin 2) Unit Unit × AgentAct (Fin 2)) (s : S) :
    (sourceLift cmp s look₁).1 = (sourceLift cmp s look₂).1 ∧
      (sourceLift cmp s look₁).2.2 = (sourceLift cmp s look₂).2.2 ∧
      eraseEntry (sourceLift cmp s look₁).2.1 = eraseEntry (sourceLift cmp s look₂).2.1 := by
  simp only [sourceLift, eraseEntry_recordEntry, erased_views_eq, and_self]

/-- Every source-lifted agent is at the same node after the round in `G₁` and in `G₂`. -/
theorem source_same_move {S : Type*}
    (cmp : S → Snap0 → S × AgentLight Unit (Fin 2) Unit Unit × AgentAct (Fin 2)) (s : S) :
    ((labelledAgentSystem G₁ perceive0).move env0 cfg0 0 (sourceLift cmp s look₁).2.2 : Fin 3) =
      ((labelledAgentSystem G₂ perceive0).move env0 cfg0 0 (sourceLift cmp s look₂).2.2 :
        Fin 3) := by
  rw [(source_same_output cmp s).2.1]
  generalize (sourceLift cmp s look₂).2.2 = a
  cases a with
  | stay => rfl
  | terminate => rfl
  | leave p => fin_cases p <;> rfl

/-! ## (a) Capped reception -/

section Reception

variable {ι Mem P W E : Type*} [DecidableEq ι]

/-- The view in which only the lights of the senders `S` are received. -/
def receive (S : Finset ι) (v : AgentSnap ι Mem P W E) : AgentSnap ι Mem P W E :=
  { v with others := fun a => if a ∈ S then v.others a else none }

/-- The full reception is the engine's view. -/
theorem receive_univ [Fintype ι] (v : AgentSnap ι Mem P W E) : receive Finset.univ v = v := by
  simp only [receive, Finset.mem_univ, ite_true]

/-- The agents whose light the engine shows (the co-located agents). -/
def senders [Fintype ι] (v : AgentSnap ι Mem P W E) : Finset ι :=
  Finset.univ.filter fun a => (v.others a).isSome

/-- **An admissible reception** under the cap `cap` ([Das2021MemoryOptimal] §2 p.3): a set of
senders of size at least `min cap #senders`, chosen by the adversary. -/
def Admissible [Fintype ι] (cap : ℕ) (v : AgentSnap ι Mem P W E) (S : Finset ι) : Prop :=
  S ⊆ senders v ∧ min cap (senders v).card ≤ S.card

/-- Receiving from all senders is the engine's view. -/
theorem receive_senders [Fintype ι] (v : AgentSnap ι Mem P W E) : receive (senders v) v = v := by
  have h : ∀ a, (if a ∈ senders v then v.others a else none) = v.others a := by
    intro a
    by_cases ha : a ∈ senders v
    · simp only [ha, ite_true]
    · simp only [ha, ite_false]
      cases hv : v.others a with
      | none => rfl
      | some m => exact absurd (by simp [senders, hv]) ha
  have h2 : (fun a => if a ∈ senders v then v.others a else none) = v.others := funext h
  unfold receive
  rw [h2]

omit [DecidableEq ι] in
/-- The engine's full reception is admissible for every cap. -/
theorem admissible_senders [Fintype ι] (cap : ℕ) (v : AgentSnap ι Mem P W E) :
    Admissible cap v (senders v) :=
  ⟨subset_rfl, min_le_right _ _⟩

/-- **The older reading on its subcase**: with at most `cap` senders, every admissible reception
is the engine's full view. -/
theorem receive_eq_of_le_cap [Fintype ι] {cap : ℕ} {v : AgentSnap ι Mem P W E} {S : Finset ι}
    (hc : (senders v).card ≤ cap) (hS : Admissible cap v S) : receive S v = v := by
  obtain ⟨hsub, hcard⟩ := hS
  rw [min_eq_right hc] at hcard
  rw [Finset.eq_of_subset_of_card_le hsub hcard]
  exact receive_senders v

end Reception

/-- Three co-located agents: the agent `0` sees agents `1` and `2`, with different lights. -/
def threeView : AgentSnap (Fin 3) Bool Unit Unit Unit :=
  { entry := none, degree := 0, arrival := id, own := true,
    others := ![none, some true, some false], board := (), extra := () }

/-- Under the cap `1`, receiving only from `1` and receiving only from `2` are both admissible. -/
theorem three_admissible : Admissible 1 threeView {1} ∧ Admissible 1 threeView {2} := by
  unfold Admissible senders threeView
  decide

/-- The two admissible receptions differ, while the engine shows both lights. -/
theorem three_receptions_differ : receive {1} threeView ≠ receive {2} threeView := by
  intro h
  have := congrArg (fun v : AgentSnap (Fin 3) Bool Unit Unit Unit => v.others 1) h
  simp [receive, threeView] at this

end MobilityMatters.Assemble.GraphAgents.PortObservation

