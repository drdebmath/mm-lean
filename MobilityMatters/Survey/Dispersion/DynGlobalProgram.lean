module

public import MobilityMatters.Assemble.GraphAgents.DynCapCore

@[expose] public section

/-!
# The solver of `dynamic-global`: the program and the decoding (11 Nov 2026)

The program of `proof/dispersion-dynamics.md` §6, for the capability model of `dynamic-global`
(present-edge sensing, 1-hop visibility, global communication: `capsG`).  It keeps no state and no
data; its light carries the label only.

* **Decode** (from the packets of the round, the same for every agent): a node is named by the set
  of the keys (`label + 1`) of the agents at it (`pktSet`); `Edge A B` when some packet of the node
  `A` has a present port whose neighbour holds the agents of `B`; `Frontier A` when some packet of
  `A` has a present port to an empty node.
* **Choose** a `Valid` list `A₀, …, A_m`: pairwise distinct named nodes, `|A₀| ≥ 2`, consecutive ones
  joined by `Edge`, `A_m` on the frontier.
* **Act**: the agent with the least key at `A_i` leaves for `A_{i+1}` (for `i = m`, for an empty
  neighbour); the others stay.  When there is no valid list, everyone stays.

Lemma (a), the decoding is faithful: `pktSet` of the packet of `j` is the set of keys at `j`'s node
(`pktSet_pkt`), named nodes are the occupied nodes (`inNodes_iff`), `Edge` and `Frontier` are
read off the present ports of the round (`edge_real`, `edge_of_port`, `frontier_real`,
`frontier_of_port`), and the naming is injective on the occupied nodes when the keys are
(`phi_inj`).
-/

namespace MobilityMatters.Survey.Dispersion.DynGlobalSolver

open MobilityMatters.Formalization MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Graphs.AgentsRound

/-! ## The program -/

/-- The light of the agents: the label only (one data state, no register). -/
abbrev Mem (D : ℕ) : Type := GraphAgentMem 1 D (RegType false)

/-- A packet of global communication. -/
abbrev Pkt (D : ℕ) : Type := CapPacket (Mem D) D

/-- The **key** of a light: its label plus one (`0` for no label). -/
def key {D : ℕ} (m : Mem D) : ℕ :=
  match m.label with
  | none => 0
  | some n => n + 1

/-- The keys of a multiset of lights. -/
def keysOf {D : ℕ} (s : Multiset (Mem D)) : Finset ℕ := (s.map key).toFinset

/-- The **name of a node**: the keys of the agent and of the agents co-located with it. -/
def labSet {D : ℕ} (own : Mem D) (here : Multiset (Mem D)) : Finset ℕ := keysOf (own ::ₘ here)

/-- The name of the node of a packet. -/
def pktSet {D : ℕ} (p : Pkt D) : Finset ℕ := labSet p.own p.here

/-- `A` names an occupied node. -/
def InNodes {D : ℕ} (Gl : Multiset (Pkt D)) (A : Finset ℕ) : Prop := ∃ p ∈ Gl, pktSet p = A

/-- A present edge from the node named `A` to the (occupied) node named `B`. -/
def Edge {D : ℕ} (Gl : Multiset (Pkt D)) (A B : Finset ℕ) : Prop :=
  ∃ p ∈ Gl, pktSet p = A ∧ ∃ q, p.present q = true ∧ p.nbr q ≠ 0 ∧ keysOf (p.nbr q) = B

/-- A present edge from the node named `A` to an empty node. -/
def Frontier {D : ℕ} (Gl : Multiset (Pkt D)) (A : Finset ℕ) : Prop :=
  ∃ p ∈ Gl, pktSet p = A ∧ ∃ q, p.present q = true ∧ p.nbr q = 0

/-- **A shifting list**: distinct named nodes, the first holding two agents or more, consecutive
ones joined by present edges, the last next to an empty node. -/
def Valid {D : ℕ} (Gl : Multiset (Pkt D)) (L : List (Finset ℕ)) : Prop :=
  ∃ h : L ≠ [], L.Nodup ∧ (∀ A ∈ L, InNodes Gl A) ∧ 2 ≤ (L.head h).card ∧
    L.IsChain (Edge Gl) ∧ Frontier Gl (L.getLast h)

/-- The agent's node is on the list and the agent has the least key there. -/
def IsMover {D : ℕ} (v : CapView (Mem D) D) (L : List (Finset ℕ)) : Prop :=
  labSet v.base.own v.base.others ∈ L ∧
    ∀ b ∈ labSet v.base.own v.base.others, key v.base.own ≤ b

/-- **The shift along the list `L`**: the least agent of `L[i]` leaves for `L[i+1]`, the least
agent of the last node for an empty neighbour. -/
noncomputable def shiftAct {D : ℕ} (v : CapView (Mem D) D) (L : List (Finset ℕ)) :
    AgentAct (Fin D) := by
  classical
  exact
    if IsMover v L then
      if hi : L.idxOf (labSet v.base.own v.base.others) + 1 < L.length then
        if hq : ∃ q, v.present q = true ∧ v.nbr q ≠ 0 ∧
            keysOf (v.nbr q) = L[L.idxOf (labSet v.base.own v.base.others) + 1] then
          .leave (Classical.choose hq)
        else .stay
      else
        if hq : ∃ q, v.present q = true ∧ v.nbr q = 0 then .leave (Classical.choose hq)
        else .stay
    else .stay

/-- **The action**: shift along a valid list chosen from the packets (the same for every agent),
or stay. -/
noncomputable def act {D : ℕ} (v : CapView (Mem D) D) : AgentAct (Fin D) := by
  classical
  exact if hL : ∃ L, Valid v.global L then shiftAct v (Classical.choose hL) else .stay

/-- **The program**: one state, one data state, no register; the light is kept. -/
noncomputable def program : CapProgram where
  states := 1
  hstates := le_rfl
  dataStates := 1
  hdata := le_rfl
  usesReg := false
  init := 0
  initLight := fun _ => ⟨⟨none, 0⟩, none, ()⟩
  compute := fun _ s v => (s, v.base.own, act v)

/-- The capabilities of `dynamic-global`. -/
def capsG : DynCaps := { sensing := true, hop1 := true, global := true }

/-! ## The decoding -/

section decode

variable (w : GraphAgentInstance) {k : ℕ} (c : Fin k → Fin w.n × Mem w.D)
  (G : SimpleGraph (Fin w.n)) (board : Fin w.n → ℕ)

/-- The view of agent `i` in the round. -/
noncomputable abbrev view (i : Fin k) : CapView (Mem w.D) w.D := capLook capsG w G board c i

/-- The keys at the node `x`. -/
noncomputable def phi (x : Fin w.n) : Finset ℕ := (capAgentsAt w c x).image fun a => key (c a).2

/-- What an agent at `x` sees through the port `q`. -/
noncomputable def nbrL (x : Fin w.n) (q : Fin w.D) : Multiset (Mem w.D) :=
  if portPresent w G x q then (capAgentsAt w c (w.G.nbr x q)).val.map fun a => (c a).2 else 0

/-- The packet of agent `j`. -/
noncomputable def pkt (j : Fin k) : Pkt w.D :=
  ⟨(c j).2, capLightsAt w c (c j).1 j, fun q => portPresent w G (c j).1 q, nbrL w c G (c j).1⟩

/-- The packets of the round. -/
noncomputable def glob : Multiset (Pkt w.D) := Finset.univ.val.map (pkt w c G)

theorem view_own (i : Fin k) : (view w c G board i).base.own = (c i).2 := rfl
theorem view_others (i : Fin k) :
    (view w c G board i).base.others = capLightsAt w c (c i).1 i := rfl
theorem view_present (i : Fin k) :
    (view w c G board i).present = fun q => portPresent w G (c i).1 q := rfl
theorem view_nbr (i : Fin k) : (view w c G board i).nbr = nbrL w c G (c i).1 := rfl
theorem view_global (i : Fin k) : (view w c G board i).global = glob w c G := rfl

theorem mem_capAgentsAt (x : Fin w.n) (a : Fin k) : a ∈ capAgentsAt w c x ↔ (c a).1 = x := by
  simp [capAgentsAt]

theorem mem_phi (x : Fin w.n) (b : ℕ) : b ∈ phi w c x ↔ ∃ a, (c a).1 = x ∧ key (c a).2 = b := by
  simp only [phi, Finset.mem_image]
  exact ⟨fun ⟨a, ha, hb⟩ => ⟨a, (mem_capAgentsAt w c x a).1 ha, hb⟩,
    fun ⟨a, ha, hb⟩ => ⟨a, (mem_capAgentsAt w c x a).2 ha, hb⟩⟩

theorem keysOf_lights (y : Fin w.n) :
    keysOf ((capAgentsAt w c y).val.map fun a => (c a).2) = phi w c y := by
  ext b
  rw [mem_phi]
  simp only [keysOf, Multiset.mem_toFinset, Multiset.mem_map, Multiset.map_map,
    Function.comp_apply, Finset.mem_val]
  exact ⟨fun ⟨a, ha, hb⟩ => ⟨a, (mem_capAgentsAt w c y a).1 ha, hb⟩,
    fun ⟨a, ha, hb⟩ => ⟨a, (mem_capAgentsAt w c y a).2 ha, hb⟩⟩

theorem labSet_at (i : Fin k) : labSet (c i).2 (capLightsAt w c (c i).1 i) = phi w c (c i).1 := by
  ext b
  simp only [labSet, keysOf, capLightsAt, Multiset.map_cons, Multiset.map_map,
    Multiset.toFinset_cons, Finset.mem_insert, Multiset.mem_toFinset, Multiset.mem_map,
    Finset.mem_val, Finset.mem_filter, Function.comp_apply, mem_phi]
  constructor
  · rintro (h | ⟨a, ⟨ha, _⟩, hb⟩)
    · exact ⟨i, rfl, h.symm⟩
    · exact ⟨a, (mem_capAgentsAt w c _ a).1 ha, hb⟩
  · rintro ⟨a, ha, hb⟩
    by_cases hai : a = i
    · subst hai; exact Or.inl hb.symm
    · exact Or.inr ⟨a, ⟨(mem_capAgentsAt w c _ a).2 ha, hai⟩, hb⟩

theorem pktSet_pkt (j : Fin k) : pktSet (pkt w c G j) = phi w c (c j).1 := labSet_at w c j

theorem phi_nonempty (x : Fin w.n) : (phi w c x).Nonempty ↔ ∃ a, (c a).1 = x := by
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨a, ha, _⟩ := (mem_phi w c x b).1 hb
    exact ⟨a, ha⟩
  · rintro ⟨a, ha⟩
    exact ⟨_, (mem_phi w c x _).2 ⟨a, ha, rfl⟩⟩

variable {w c} in
theorem phi_inj (hkey : Function.Injective fun a => key (c a).2) {x y : Fin w.n}
    (hx : ∃ a, (c a).1 = x) (hxy : phi w c x = phi w c y) : x = y := by
  obtain ⟨a, ha⟩ := hx
  have hb : key (c a).2 ∈ phi w c y := hxy ▸ (mem_phi w c x _).2 ⟨a, ha, rfl⟩
  obtain ⟨a', ha', hk⟩ := (mem_phi w c y _).1 hb
  have : a' = a := hkey hk
  subst this
  exact ha.symm.trans ha'

variable {w c} in
theorem phi_card (hkey : Function.Injective fun a => key (c a).2) (x : Fin w.n) :
    (phi w c x).card = (capAgentsAt w c x).card :=
  Finset.card_image_of_injective _ hkey

theorem lights_eq_zero (y : Fin w.n) :
    (capAgentsAt w c y).val.map (fun a => (c a).2) = 0 ↔ ¬ ∃ a, (c a).1 = y := by
  rw [Multiset.map_eq_zero, Finset.val_eq_zero, Finset.eq_empty_iff_forall_notMem, not_exists]
  exact forall_congr' fun a => not_congr (mem_capAgentsAt w c y a)

theorem nbrL_of_present {x : Fin w.n} {q : Fin w.D} (h : portPresent w G x q = true) :
    nbrL w c G x q = (capAgentsAt w c (w.G.nbr x q)).val.map fun a => (c a).2 := by
  unfold nbrL
  exact ite_eq_left_iff.mpr fun h' => absurd h h'

theorem mem_glob (p : Pkt w.D) : p ∈ glob w c G ↔ ∃ j, pkt w c G j = p := by
  simp [glob]

/-- Named nodes are the occupied nodes. -/
theorem inNodes_iff (A : Finset ℕ) :
    InNodes (glob w c G) A ↔ ∃ x, (∃ a, (c a).1 = x) ∧ phi w c x = A := by
  constructor
  · rintro ⟨p, hp, hA⟩
    obtain ⟨j, rfl⟩ := (mem_glob w c G p).1 hp
    exact ⟨(c j).1, ⟨j, rfl⟩, (pktSet_pkt w c G j).symm.trans hA⟩
  · rintro ⟨x, ⟨a, ha⟩, hA⟩
    refine ⟨pkt w c G a, (mem_glob w c G _).2 ⟨a, rfl⟩, ?_⟩
    rw [pktSet_pkt, ha, hA]

/-- An `Edge` is a present port from an occupied node to an occupied node. -/
theorem edge_real {A B : Finset ℕ} (h : Edge (glob w c G) A B) :
    ∃ j, phi w c (c j).1 = A ∧ ∃ q, portPresent w G (c j).1 q = true ∧
      nbrL w c G (c j).1 q ≠ 0 ∧ keysOf (nbrL w c G (c j).1 q) = B := by
  obtain ⟨p, hp, hA, q, hq⟩ := h
  obtain ⟨j, rfl⟩ := (mem_glob w c G p).1 hp
  exact ⟨j, (pktSet_pkt w c G j).symm.trans hA, q, hq⟩

theorem edge_of_port (j : Fin k) (q : Fin w.D) (hq : portPresent w G (c j).1 q = true)
    (hocc : ∃ a, (c a).1 = w.G.nbr (c j).1 q) :
    Edge (glob w c G) (phi w c (c j).1) (phi w c (w.G.nbr (c j).1 q)) := by
  refine ⟨pkt w c G j, (mem_glob w c G _).2 ⟨j, rfl⟩, pktSet_pkt w c G j, q, hq, ?_, ?_⟩
  · change nbrL w c G (c j).1 q ≠ 0
    rw [nbrL_of_present w c G hq]
    exact fun h0 => (lights_eq_zero w c _).1 h0 hocc
  · change keysOf (nbrL w c G (c j).1 q) = _
    rw [nbrL_of_present w c G hq, keysOf_lights]

/-- `Frontier` is a present port from an occupied node to an empty node. -/
theorem frontier_real {A : Finset ℕ} (h : Frontier (glob w c G) A) :
    ∃ j, phi w c (c j).1 = A ∧ ∃ q, portPresent w G (c j).1 q = true ∧
      nbrL w c G (c j).1 q = 0 := by
  obtain ⟨p, hp, hA, q, hq⟩ := h
  obtain ⟨j, rfl⟩ := (mem_glob w c G p).1 hp
  exact ⟨j, (pktSet_pkt w c G j).symm.trans hA, q, hq⟩

theorem frontier_of_port (j : Fin k) (q : Fin w.D) (hq : portPresent w G (c j).1 q = true)
    (hemp : ¬ ∃ a, (c a).1 = w.G.nbr (c j).1 q) :
    Frontier (glob w c G) (phi w c (c j).1) := by
  refine ⟨pkt w c G j, (mem_glob w c G _).2 ⟨j, rfl⟩, pktSet_pkt w c G j, q, hq, ?_⟩
  change nbrL w c G (c j).1 q = 0
  rw [nbrL_of_present w c G hq]
  exact (lights_eq_zero w c _).2 hemp

end decode

end MobilityMatters.Survey.Dispersion.DynGlobalSolver
