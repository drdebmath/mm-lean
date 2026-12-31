module

public import MobilityMatters.Assemble.GraphAgents.Core

@[expose] public section

/-!
# A uniform dispersion program for rooted starts: the group DFS

One index-free program (`dfsProgram`) for every team and every port-labelled graph: the classical
**group DFS** of rooted dispersion ([Augustine2018Tradeoffs], §4; [Kshemkalyani2019Efficient]).
All `k` agents start on one node (the root).  The agents that are not settled move together, as
one **group**, along a depth-first traversal; at every newly reached node the group agent with
the smallest label **settles**, and it stores the port through which the group entered the node
(the **parent port**); backtracking reads that port.

The memory of an agent is its role (three values, the carried data) and one port register (the
`entry` of its memory).  The roles (`Role`):

* a **settled** agent never moves and never changes its memory: its register is the parent
  port of its node (`none` at the root);
* an **explore** agent is in the group, at the node the traversal is at; its register is the
  last port of the node the group probed (`none` at the root before the first probe);
* a **probe** agent is in the group, just arrived through a probed port; its register is the
  port back.

The rule (`rule`), for an agent that is not settled:

* **probe**, no settled agent at the node (the node is new): the agent with the smallest label
  settles, keeping its register (the parent port); the others become explore agents with the
  same register (the group now scans the new node from its parent port on);
* **probe**, a settled agent at the node (the node was visited): go back through the register,
  as an explore agent whose register is the port just probed;
* **explore**, a settled agent with parent port `par` at the node: the next port is
  `p = (register + 1) mod deg` (port `0` when the register is empty).  If `p` is the parent
  port, the scan of the node is over: the group **backtracks** through `p`, as explore agents
  (their register, the port they arrive by, is the port of the parent that the parent's scan
  is at).  Otherwise the group **probes** `p`.

All the agents of the group see the same view (up to labels) and take the same action, so the
group moves together; the settled agents do not act.  The time bound and the correctness are
proved in `GroupDFSRun.lean`; the engine runs are bridged in `GroupDFSRows.lean`.

The program reads the co-located agents (it is admissible for every communication model other
than `none`) and assumes nothing about the timing in its definition; the proofs use the
synchronous timing (the group moves together in every round).
-/

namespace MobilityMatters.Survey.Dispersion.GroupDFS

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents

/-! ## The roles and the memory -/

/-- The role of an agent. -/
inductive Role where
  | probe
  | explore
  | settled
  deriving DecidableEq

/-- The code of a role in the carried data `Fin 3`. -/
def Role.code : Role → Fin 3
  | .probe => 0
  | .explore => 1
  | .settled => 2

/-- The role a code stands for. -/
def roleOf (x : Fin 3) : Role :=
  match x.val with
  | 0 => .probe
  | 1 => .explore
  | _ => .settled

/-- Decoding the code of a role gives the role back: for every `r : Role`, `roleOf r.code = r`. This is the inverse property of `Role.code` and `roleOf`; no hypothesis is needed. -/
@[simp] theorem roleOf_code (r : Role) : roleOf r.code = r := by
  cases r <;> rfl

/-- The memory of an agent (its light): the port register, the code of its role and its
label. -/
abbrev Mem (D : ℕ) := GraphAgentMem 3 D

/-- The role of an agent. -/
def role {D : ℕ} (m : Mem D) : Role := roleOf m.mem.data

/-- The port register of an agent. -/
def ent {D : ℕ} (m : Mem D) : Option (Fin D) := m.mem.entry

/-- The label read as a number. -/
def key {D : ℕ} (m : Mem D) : ℕ := m.label.getD 0

/-- The memory of role `r`, register `e` and label `l`. -/
def mk (D : ℕ) (r : Role) (e : Option (Fin D)) (l : Option ℕ) : Mem D :=
  ⟨⟨e, r.code⟩, l, ()⟩
/-- `role` reads back the role stored by `mk`: for every `D`, role `r`, register `e` and label `l`, `role (mk D r e l) = r`. -/
@[simp] theorem role_mk (D : ℕ) (r : Role) (e : Option (Fin D)) (l : Option ℕ) :
    role (mk D r e l) = r := by
  simp [role, mk]

/-- `ent` reads back the register stored by `mk`: for every `D`, role `r`, register `e` and label `l`, `ent (mk D r e l) = e`. -/
@[simp] theorem ent_mk (D : ℕ) (r : Role) (e : Option (Fin D)) (l : Option ℕ) :
    ent (mk D r e l) = e := rfl

/-- The label stored by `mk` is read back unchanged: for every `D`, role `r`, register `e` and label `l`, `(mk D r e l).label = l`. -/
@[simp] theorem label_mk (D : ℕ) (r : Role) (e : Option (Fin D)) (l : Option ℕ) :
    (mk D r e l).label = l := rfl

/-- The index of the next port to probe, after the register `e`, at a node of degree `deg`. -/
def nextIdx (deg : ℕ) {D : ℕ} (e : Option (Fin D)) : ℕ :=
  match e with
  | none => 0
  | some x => (x.val + 1) % deg

/-- The parent port of a settled agent among the memories `O`, when there is one. -/
noncomputable def settledPar {D : ℕ} (O : Multiset (Mem D)) : Option (Option (Fin D)) := by
  classical
  exact if h : ∃ m ∈ O, role m = .settled then some (ent (Classical.choose h)) else none

/-- If no settled agent is present in `O`, there is no parent port to read off, so `settledPar O` is `none`. -/
theorem settledPar_none {D : ℕ} {O : Multiset (Mem D)}
    (h : ¬ ∃ m ∈ O, role m = .settled) : settledPar O = none := by
  unfold settledPar
  simp [h]

/-- If every settled memory of `O` has the register `x`, and there is one, the parent port read
off `O` is `x`. -/
theorem settledPar_some {D : ℕ} {O : Multiset (Mem D)} {x : Option (Fin D)}
    (hex : ∃ m ∈ O, role m = .settled)
    (hall : ∀ m ∈ O, role m = .settled → ent m = x) :
    settledPar O = some x := by
  unfold settledPar
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  obtain ⟨h1, h2⟩ := Classical.choose_spec hex
  rw [hall _ h1 h2]

/-! ## The rule -/

/-- The **rule** of the program: the new memory and the action, from the degree of the node,
its arrival ports, the agent's own memory and the memories of the co-located agents. -/
noncomputable def rule (D deg : ℕ) (arr : Fin D → Fin D) (me : Mem D) (O : Multiset (Mem D)) :
    Mem D × AgentAct (Fin D) := by
  classical
  exact match role me with
  | .settled => (me, .stay)
  | .probe =>
    match settledPar O with
    | none =>
      if ∀ m ∈ O, key me < key m then (mk D .settled (ent me) me.label, .stay)
      else (mk D .explore (ent me) me.label, .stay)
    | some _ =>
      match ent me with
      | some q => (mk D .explore (some (arr q)) me.label, .leave q)
      | none => (me, .stay)
  | .explore =>
    match settledPar O with
    | none => (me, .stay)
    | some par =>
      if h : nextIdx deg (ent me) < deg ∧ nextIdx deg (ent me) < D then
        if par = some ⟨nextIdx deg (ent me), h.2⟩ then
          (mk D .explore (some (arr ⟨nextIdx deg (ent me), h.2⟩)) me.label,
            .leave ⟨nextIdx deg (ent me), h.2⟩)
        else
          (mk D .probe (some (arr ⟨nextIdx deg (ent me), h.2⟩)) me.label,
            .leave ⟨nextIdx deg (ent me), h.2⟩)
      else (me, .stay)

/-! ### The cases of the rule -/

section cases
variable {D deg : ℕ} {arr : Fin D → Fin D} {me : Mem D} {O : Multiset (Mem D)}

/-- A settled agent never moves and never changes its memory: the rule returns its own memory and the `.stay` action. -/
theorem rule_settled (h : role me = .settled) : rule D deg arr me O = (me, .stay) := by
  unfold rule; split <;> simp_all

/-- A probe agent at a new node (no settled agent present, so `settledPar O = none`) whose label is the smallest among the co-located agents settles: the rule returns a settled memory with the same register and label, and the `.stay` action. -/
theorem rule_probe_settle (h : role me = .probe) (hs : settledPar O = none)
    (hc : ∀ m ∈ O, key me < key m) :
    rule D deg arr me O = (mk D .settled (ent me) me.label, .stay) := by
  unfold rule; split <;> simp_all

/-- A probe agent at a new node that is not the smallest: if `role me = .probe`, `settledPar O = none` (no settled agent among the co-located memories `O`), and `me` is not strictly smaller in `key` than every memory in `O`, then `me` becomes an explore agent keeping its register `ent me` and its label, and stays. -/
theorem rule_probe_wait (h : role me = .probe) (hs : settledPar O = none)
    (hc : ¬ ∀ m ∈ O, key me < key m) :
    rule D deg arr me O = (mk D .explore (ent me) me.label, .stay) := by
  unfold rule; split <;> simp_all

/-- A probe agent that arrived at an already visited node goes back: if `role me = .probe`, `settledPar O = some x` (some settled agent is present, its parent port `x` is not used here) and `ent me = some q`, then the rule returns an explore memory with register `arr q` and the same label, together with the action `.leave q`. -/
theorem rule_probe_back {x : Option (Fin D)} {q : Fin D} (h : role me = .probe)
    (hs : settledPar O = some x) (hq : ent me = some q) :
    rule D deg arr me O = (mk D .explore (some (arr q)) me.label, .leave q) := by
  unfold rule; split <;> simp_all

/-- A probe agent at a visited node with no register stays put: if `role me = .probe`, `settledPar O = some x` (a settled agent is present) and `ent me = none`, then the rule returns `me` unchanged and the `.stay` action. -/
theorem rule_probe_none {x : Option (Fin D)} (h : role me = .probe)
    (hs : settledPar O = some x) (hq : ent me = none) :
    rule D deg arr me O = (me, .stay) := by
  unfold rule; split <;> simp_all

/-- An explore agent at a node with no settled agent stays put: if `role me = .explore` and `settledPar O = none`, then the rule returns `me` unchanged and the `.stay` action. -/
theorem rule_explore_none (h : role me = .explore) (hs : settledPar O = none) :
    rule D deg arr me O = (me, .stay) := by
  unfold rule; split <;> simp_all

/-- **The explore step**: the group leaves through the next port `p`, backtracking (explore)
when `p` is the parent port and probing otherwise. -/
theorem rule_explore {par : Option (Fin D)} {p : Fin D} (h : role me = .explore)
    (hs : settledPar O = some par) (hp : p.val = nextIdx deg (ent me)) (hpd : p.val < deg) :
    rule D deg arr me O =
      (mk D (if par = some p then .explore else .probe) (some (arr p)) me.label, .leave p) := by
  have h1 : nextIdx deg (ent me) < deg ∧ nextIdx deg (ent me) < D := ⟨hp ▸ hpd, hp ▸ p.isLt⟩
  have hpe : (⟨nextIdx deg (ent me), h1.2⟩ : Fin D) = p := Fin.ext hp.symm
  unfold rule
  simp only [h, hs]
  rw [dite_eq_left_of_eq_true (eq_true h1)]
  simp only [hpe]
  split_ifs <;> rfl

/-- An explore agent at a visited node whose next port index is out of range stays put: if `role me = .explore`, `settledPar O = some par` and `¬ nextIdx deg (ent me) < deg`, then the rule returns `me` unchanged and the `.stay` action. The hypothesis rules out the first condition for leaving through the next port. -/
theorem rule_explore_stay {par : Option (Fin D)} (h : role me = .explore)
    (hs : settledPar O = some par) (hp : ¬ nextIdx deg (ent me) < deg) :
    rule D deg arr me O = (me, .stay) := by
  unfold rule
  simp only [h, hs]
  rw [dite_eq_right_of_eq_false (eq_false (fun h' => hp h'.1))]

end cases

/-- The rule never changes an agent's label: for every `D`, `deg`, arrival-port map `arr`, memory `me` and co-located memories `O`, the label of the first component of `rule D deg arr me O` is `me.label`, in every branch of the rule. -/
theorem rule_label (D deg : ℕ) (arr : Fin D → Fin D) (me : Mem D) (O : Multiset (Mem D)) :
    (rule D deg arr me O).1.label = me.label := by
  unfold rule
  split
  · rfl
  · split
    · split <;> rfl
    · split <;> rfl
  · split
    · rfl
    · split
      · split <;> rfl
      · rfl

/-- **The outcomes of the rule.** -/
theorem rule_cases (D deg : ℕ) (arr : Fin D → Fin D) (me : Mem D) (O : Multiset (Mem D)) :
    rule D deg arr me O = (me, .stay) ∨
    (role me = .probe ∧ settledPar O = none ∧ (∀ m ∈ O, key me < key m) ∧
      rule D deg arr me O = (mk D .settled (ent me) me.label, .stay)) ∨
    (role me = .probe ∧ settledPar O = none ∧ ¬ (∀ m ∈ O, key me < key m) ∧
      rule D deg arr me O = (mk D .explore (ent me) me.label, .stay)) ∨
    (∃ x q, role me = .probe ∧ settledPar O = some x ∧ ent me = some q ∧
      rule D deg arr me O = (mk D .explore (some (arr q)) me.label, .leave q)) ∨
    (∃ par p, role me = .explore ∧ settledPar O = some par ∧ p.val = nextIdx deg (ent me) ∧
      p.val < deg ∧
      rule D deg arr me O =
        (mk D (if par = some p then .explore else .probe) (some (arr p)) me.label,
          .leave p)) := by
  rcases hr : role me with _ | _ | _
  · rcases hs : settledPar O with _ | x
    · by_cases hc : ∀ m ∈ O, key me < key m
      · exact Or.inr (Or.inl ⟨rfl, rfl, hc, rule_probe_settle hr hs hc⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hc, rule_probe_wait hr hs hc⟩))
    · rcases hq : ent me with _ | q
      · exact Or.inl (rule_probe_none hr hs hq)
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨x, q, rfl, rfl, rfl, rule_probe_back hr hs hq⟩)))
  · rcases hs : settledPar O with _ | par
    · exact Or.inl (rule_explore_none hr hs)
    · by_cases hp : nextIdx deg (ent me) < deg ∧ nextIdx deg (ent me) < D
      · let p : Fin D := ⟨nextIdx deg (ent me), hp.2⟩
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨par, p, rfl, rfl, rfl, hp.1,
          rule_explore hr hs rfl hp.1⟩)))
      · left
        unfold rule
        simp only [hr, hs]
        rw [dite_eq_right_of_eq_false (eq_false hp)]
  · exact Or.inl (rule_settled hr)

/-! ## The program -/

/-- The default output (dispersion reads no output). -/
def noOutput : AgentOutput := ⟨none, none, none, none⟩

/-- **The uniform program**: one internal state, three values of carried data (the role) and
the port register.  Every agent starts as a probe with an empty register. -/
noncomputable def dfsProgram : GraphUniformProgram where
  states := 1
  hstates := le_rfl
  dataStates := 3
  hdata := by norm_num
  init := 0
  initLight := fun D => ⟨⟨none, Role.code .probe⟩, none, ()⟩
  compute := fun D s v => (s, rule D v.degree v.arrival v.own v.others)
  output := fun _ => ⟨fun _ _ => noOutput⟩

/-- The program reads the co-located agents; it is admissible for every communication model
other than `none`. This unfolds the definitionally equal legacy admissibility guard. -/
theorem dfsProgram_admissible (axes : GraphAgentAxes) (h : axes.communication ≠ .none) :
    (axes.communication = .none → dfsProgram.Silent) := fun hc => absurd hc h

end MobilityMatters.Survey.Dispersion.GroupDFS
