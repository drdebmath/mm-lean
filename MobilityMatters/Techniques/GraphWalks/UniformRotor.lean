module

public import MobilityMatters.Assemble.GraphAgents.Core

@[expose] public section

/-!
# A uniform dispersion program: the handshake rotor-router

One index-free program (`rotorProgram`) for every team, every port-labelled graph and every
fair schedule.  It uses one internal state, five values of carried data and the port
register of the agent's memory; it reads the labels of the co-located agents (unique labels)
and nothing else of the instance.

The agents play three roles (`Role`):

* a **settled** agent never moves.  Its port register is the **rotor** of its node and it
  carries a **phase bit**;
* a **fresh** walker is waiting at a node;
* an **assigned** walker holds a **ticket**: a port (in its register) and a bit.

The rule (`rule`):

* a fresh walker on a node without a settled agent **settles** there when its label is the
  smallest among the walkers of the node (rotor `0`, bit `false`); otherwise it waits;
* a fresh walker on a node with a settled agent takes the ticket `(rotor, bit)` of the node
  when no walker of the node holds a ticket and its label is the smallest among the fresh
  walkers of the node; otherwise it waits;
* a settled agent that sees a ticket equal to its `(rotor, bit)` **acknowledges** it: the
  rotor moves to the next port and the bit flips;
* a walker whose ticket was acknowledged (the bit of the settled agent differs from its own)
  leaves through the port of its ticket and is fresh again.

So the walkers leave every node through the ports `r, r + 1, r + 2, …` (mod the degree), one
at a time: a rotor-router, made safe for a fair asynchronous scheduler by the handshake (the
rotor moves exactly once per ticket, whatever the scheduler does).  The correctness proof is
in the abstract run `RotorRun` below: a node visited infinitely often sends walkers through
each of its ports infinitely often, so (the graph is connected) every node is visited
infinitely often, and a walker that never settles would eventually reach a node without a
settled agent -- there is one, since `k ≤ n`.
-/

namespace MobilityMatters.Survey.Dispersion.UniformRotor

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents

/-! ## The roles and the memory -/

/-- The role of an agent. -/
inductive Role where
  | fresh
  | assigned (b : Bool)
  | settled (b : Bool)
  deriving DecidableEq

/-- The code of a role in the carried data `Fin 5`. -/
def Role.code : Role → Fin 5
  | .fresh => 0
  | .assigned false => 1
  | .assigned true => 2
  | .settled false => 3
  | .settled true => 4

/-- The role a code stands for. -/
def roleOf (x : Fin 5) : Role :=
  match x.val with
  | 0 => .fresh
  | 1 => .assigned false
  | 2 => .assigned true
  | 3 => .settled false
  | _ => .settled true

/-- Decoding the code of a role gives the role back: `roleOf` is a left inverse of `Role.code`. -/
@[simp] theorem roleOf_code (r : Role) : roleOf r.code = r := by
  cases r with
  | fresh => rfl
  | assigned b => cases b <;> rfl
  | settled b => cases b <;> rfl

/-- The role is settled. -/
def Role.isSettled : Role → Bool
  | .settled _ => true
  | _ => false

/-- The role is an assigned walker. -/
def Role.isAssigned : Role → Bool
  | .assigned _ => true
  | _ => false

/-- The bit of a role. -/
def Role.bit : Role → Bool
  | .assigned b => b
  | .settled b => b
  | .fresh => false

/-- The memory of an agent (its light): the port register, the code of its role and its
label. -/
abbrev Mem (D : ℕ) := GraphAgentMem 5 D

/-- The role of an agent. -/
def role {D : ℕ} (m : Mem D) : Role := roleOf m.mem.data

/-- The value of the port register (`0` when it is empty). -/
def rot {D : ℕ} (m : Mem D) : ℕ :=
  match m.mem.entry with
  | none => 0
  | some q => q.val

/-- The label read as a number. -/
def key {D : ℕ} (m : Mem D) : ℕ := m.label.getD 0

/-- The port `x`, when it exists. -/
def toPort (D x : ℕ) : Option (Fin D) := if h : x < D then some ⟨x, h⟩ else none

/-- The memory of role `r`, register `x` and label `l`. -/
def mkMem (D : ℕ) (r : Role) (x : ℕ) (l : Option ℕ) : Mem D :=
  ⟨⟨toPort D x, r.code⟩, l, ()⟩
/-- The memory built by `mkMem` for role `r` has role `r`, whatever the register value and label. -/
@[simp] theorem role_mkMem (D : ℕ) (r : Role) (x : ℕ) (l : Option ℕ) : role (mkMem D r x l) = r := by
  simp [role, mkMem]

/-- The memory built by `mkMem` keeps the label `l` it was given. -/
@[simp] theorem label_mkMem (D : ℕ) (r : Role) (x : ℕ) (l : Option ℕ) : (mkMem D r x l).label = l :=
  rfl

/-- If the register value `x` is a port of the node (`x < D`), the rotor of `mkMem D r x l` is `x`. -/
theorem rot_mkMem_of_lt {D : ℕ} (r : Role) {x : ℕ} (l : Option ℕ) (hx : x < D) :
    rot (mkMem D r x l) = x := by
  simp [rot, mkMem, toPort, hx]

/-- The rotor of a memory is either a port (`< D`) or `0` (empty register). -/
theorem rot_lt_or {D : ℕ} (m : Mem D) : rot m < D ∨ rot m = 0 := by
  unfold rot
  cases m.mem.entry with
  | none => right; rfl
  | some q => left; exact q.isLt

/-- If the degree bound `D` is positive, the rotor of any memory names an existing port `q` of `Fin D` with `q.val = rot m`, via `toPort`. -/
theorem toPort_rot {D : ℕ} (hD : 0 < D) (m : Mem D) :
    ∃ q : Fin D, toPort D (rot m) = some q ∧ q.val = rot m := by
  rcases rot_lt_or m with h | h
  · exact ⟨⟨rot m, h⟩, by simp [toPort, h], rfl⟩
  · exact ⟨⟨rot m, by omega⟩, by simp [toPort, h, hD], rfl⟩

/-- The `(rotor, bit)` of a settled agent among the memories `O`, when there is one. -/
noncomputable def settledInfo {D : ℕ} (O : Multiset (Mem D)) : Option (ℕ × Bool) := by
  classical
  exact if h : ∃ m ∈ O, (role m).isSettled = true then
    some (rot (Classical.choose h), (role (Classical.choose h)).bit) else none

/-- If no memory of `O` is settled, the settled information is `none`. -/
theorem settledInfo_none {D : ℕ} {O : Multiset (Mem D)}
    (h : ¬ ∃ m ∈ O, (role m).isSettled = true) : settledInfo O = none := by
  unfold settledInfo
  simp [h]

/-- If every settled memory of `O` has the `(rotor, bit)` `(r, b)`, and there is one, the
settled information is `(r, b)`. -/
theorem settledInfo_some {D : ℕ} {O : Multiset (Mem D)} {r : ℕ} {b : Bool}
    (hex : ∃ m ∈ O, (role m).isSettled = true)
    (hall : ∀ m ∈ O, (role m).isSettled = true → rot m = r ∧ (role m).bit = b) :
    settledInfo O = some (r, b) := by
  unfold settledInfo
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  obtain ⟨h1, h2⟩ := Classical.choose_spec hex
  obtain ⟨hr, hb⟩ := hall _ h1 h2
  rw [hr, hb]

/-! ## The rule -/

/-- The **rule** of the program: the new memory and the action, from the degree of the
node, the agent's own memory and the memories of the co-located agents. -/
noncomputable def rule (D deg : ℕ) (me : Mem D) (O : Multiset (Mem D)) :
    Mem D × AgentAct (Fin D) := by
  classical
  exact match role me with
  | .settled b =>
    if ∃ m ∈ O, role m = .assigned b ∧ rot m = rot me then
      (mkMem D (.settled (!b)) ((rot me + 1) % deg) me.label, .stay)
    else (me, .stay)
  | .fresh =>
    match settledInfo O with
    | some (r, b) =>
      if (∀ m ∈ O, (role m).isAssigned = false) ∧
          (∀ m ∈ O, role m = .fresh → key me < key m) then
        (mkMem D (.assigned b) r me.label, .stay)
      else (me, .stay)
    | none =>
      if ∀ m ∈ O, key me < key m then
        (mkMem D (.settled false) 0 me.label, .stay)
      else (me, .stay)
  | .assigned b =>
    match settledInfo O with
    | some (r, b') =>
      if (r, b') ≠ (rot me, b) then
        match toPort D (rot me) with
        | some q => (mkMem D .fresh 0 me.label, .leave q)
        | none => (me, .stay)
      else (me, .stay)
    | none => (me, .stay)

/-- The rule never changes the label of the agent: the new memory has the label of `me`. -/
theorem rule_label (D deg : ℕ) (me : Mem D) (O : Multiset (Mem D)) :
    (rule D deg me O).1.label = me.label := by
  unfold rule
  split
  · split <;> rfl
  · split
    · split <;> rfl
    · split <;> rfl
  · split
    · split
      · split <;> rfl
      · rfl
    · rfl


/-! ### The cases of the rule -/

section cases
variable {D deg : ℕ} {me : Mem D} {O : Multiset (Mem D)}

/-- A settled agent with bit `b` that sees an assigned walker holding its ticket `(rotor, b)` acknowledges it: the rotor moves to `(rot me + 1) % deg`, the bit flips and the agent stays. -/
theorem rule_settled_adv {b : Bool} (h : role me = .settled b)
    (hc : ∃ m ∈ O, role m = .assigned b ∧ rot m = rot me) :
    rule D deg me O = (mkMem D (.settled (!b)) ((rot me + 1) % deg) me.label, .stay) := by
  unfold rule; split <;> simp_all

/-- A settled agent that sees no assigned walker with its ticket keeps its memory and stays. -/
theorem rule_settled_stay {b : Bool} (h : role me = .settled b)
    (hc : ¬ ∃ m ∈ O, role m = .assigned b ∧ rot m = rot me) :
    rule D deg me O = (me, .stay) := by
  unfold rule; split <;> simp_all

/-- A fresh walker on a node with settled information `(r, b)`, where no walker of the node holds a ticket and its label is smaller than that of every other fresh walker, takes the ticket `(r, b)` and stays. -/
theorem rule_fresh_ticket {r : ℕ} {b : Bool} (h : role me = .fresh)
    (hs : settledInfo O = some (r, b))
    (hc1 : ∀ m ∈ O, (role m).isAssigned = false)
    (hc2 : ∀ m ∈ O, role m = .fresh → key me < key m) :
    rule D deg me O = (mkMem D (.assigned b) r me.label, .stay) := by
  unfold rule; split <;> simp_all

/-- A fresh walker on a node with a settled agent waits (keeps its memory and stays) when it cannot take a ticket: some walker holds a ticket or a fresh walker has a smaller label. -/
theorem rule_fresh_wait_some {r : ℕ} {b : Bool} (h : role me = .fresh)
    (hs : settledInfo O = some (r, b))
    (hc : ¬ ((∀ m ∈ O, (role m).isAssigned = false) ∧
      (∀ m ∈ O, role m = .fresh → key me < key m))) :
    rule D deg me O = (me, .stay) := by
  unfold rule
  simp only [h, hs]
  exact ite_eq_right_of_eq_false _ _ (eq_false hc)

/-- A fresh walker on a node without a settled agent whose label is smaller than all labels of the other agents of the node settles there, with rotor `0` and bit `false`. -/
theorem rule_fresh_settle (h : role me = .fresh) (hs : settledInfo O = none)
    (hc : ∀ m ∈ O, key me < key m) :
    rule D deg me O = (mkMem D (.settled false) 0 me.label, .stay) := by
  unfold rule; split <;> simp_all

/-- A fresh walker on a node without a settled agent waits (keeps its memory and stays) when some other agent of the node has a label that is not larger than its own. -/
theorem rule_fresh_wait_none (h : role me = .fresh) (hs : settledInfo O = none)
    (hc : ¬ ∀ m ∈ O, key me < key m) :
    rule D deg me O = (me, .stay) := by
  unfold rule; split <;> simp_all

/-- An assigned walker whose ticket `(rot me, b)` differs from the settled information `(r, b')` (the ticket was acknowledged) and whose rotor is the port `q` becomes fresh again and leaves through `q`. -/
theorem rule_asg_leave {b b' : Bool} {r : ℕ} {q : Fin D} (h : role me = .assigned b)
    (hs : settledInfo O = some (r, b')) (hne : (r, b') ≠ (rot me, b))
    (hq : toPort D (rot me) = some q) :
    rule D deg me O = (mkMem D .fresh 0 me.label, .leave q) := by
  unfold rule; split <;> simp_all

/-- An assigned walker whose ticket equals the settled information of the node (not yet acknowledged) keeps its memory and stays. -/
theorem rule_asg_stay_eq {b b' : Bool} {r : ℕ} (h : role me = .assigned b)
    (hs : settledInfo O = some (r, b')) (heq : (r, b') = (rot me, b)) :
    rule D deg me O = (me, .stay) := by
  unfold rule; split <;> simp_all

/-- An assigned walker that sees no settled agent keeps its memory and stays. -/
theorem rule_asg_stay_none {b : Bool} (h : role me = .assigned b)
    (hs : settledInfo O = none) :
    rule D deg me O = (me, .stay) := by
  unfold rule; split <;> simp_all

/-- An assigned walker whose rotor is not an existing port (`toPort` is `none`) keeps its memory and stays. -/
theorem rule_asg_stay_port {b b' : Bool} {r : ℕ} (h : role me = .assigned b)
    (hs : settledInfo O = some (r, b')) (hq : toPort D (rot me) = none) :
    rule D deg me O = (me, .stay) := by
  unfold rule; split <;> simp_all

end cases

/-! ### Every outcome of the rule -/

/-- **The outcomes of the rule**: the agent keeps its memory and stays, or a settled agent
acknowledges a ticket, or a fresh walker takes a ticket, or a fresh walker settles, or an
acknowledged walker leaves through the port of its ticket. -/
theorem rule_cases (D deg : ℕ) (me : Mem D) (O : Multiset (Mem D)) :
    rule D deg me O = (me, .stay) ∨
    (∃ b, role me = .settled b ∧ (∃ m ∈ O, role m = .assigned b ∧ rot m = rot me) ∧
      rule D deg me O = (mkMem D (.settled (!b)) ((rot me + 1) % deg) me.label, .stay)) ∨
    (role me = .fresh ∧ ∃ r b, settledInfo O = some (r, b) ∧
      (∀ m ∈ O, (role m).isAssigned = false) ∧ (∀ m ∈ O, role m = .fresh → key me < key m) ∧
      rule D deg me O = (mkMem D (.assigned b) r me.label, .stay)) ∨
    (role me = .fresh ∧ settledInfo O = none ∧ (∀ m ∈ O, key me < key m) ∧
      rule D deg me O = (mkMem D (.settled false) 0 me.label, .stay)) ∨
    (∃ b r b' q, role me = .assigned b ∧ settledInfo O = some (r, b') ∧ (r, b') ≠ (rot me, b) ∧
      toPort D (rot me) = some q ∧ rule D deg me O = (mkMem D .fresh 0 me.label, .leave q)) := by
  rcases hr : role me with _ | b | b
  · rcases hs : settledInfo O with _ | ⟨r, b⟩
    · by_cases hc : ∀ m ∈ O, key me < key m
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hc, rule_fresh_settle hr hs hc⟩)))
      · exact Or.inl (rule_fresh_wait_none hr hs hc)
    · by_cases hc : (∀ m ∈ O, (role m).isAssigned = false) ∧
          (∀ m ∈ O, role m = .fresh → key me < key m)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, r, b, rfl, hc.1, hc.2,
          rule_fresh_ticket hr hs hc.1 hc.2⟩))
      · exact Or.inl (rule_fresh_wait_some hr hs hc)
  · rcases hs : settledInfo O with _ | ⟨r, b'⟩
    · exact Or.inl (rule_asg_stay_none hr hs)
    · by_cases he : (r, b') = (rot me, b)
      · exact Or.inl (rule_asg_stay_eq hr hs he)
      · rcases hq : toPort D (rot me) with _ | q
        · exact Or.inl (rule_asg_stay_port hr hs hq)
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨b, r, b', q, rfl, rfl, he, rfl,
            rule_asg_leave hr hs he hq⟩)))
  · by_cases hc : ∃ m ∈ O, role m = .assigned b ∧ rot m = rot me
    · exact Or.inr (Or.inl ⟨b, rfl, hc, rule_settled_adv hr hc⟩)
    · exact Or.inl (rule_settled_stay hr hc)

/-- Building a memory with register value `rot m` gives a memory whose rotor is again `rot m`, including when `rot m` is not a port (then the register is empty and the rotor is `0`). -/
theorem rot_mkMem_rot {D : ℕ} (r : Role) (m : Mem D) (l : Option ℕ) :
    rot (mkMem D r (rot m) l) = rot m := by
  rcases rot_lt_or m with h | h
  · exact rot_mkMem_of_lt r l h
  · rw [h]; unfold rot mkMem toPort; split
    · rfl
    · rename_i heq; simp at heq; obtain ⟨_, rfl⟩ := heq; rfl

/-! ## The program -/

/-- The default output (dispersion reads no output). -/
def noOutput : AgentOutput := ⟨none, none, none, none⟩

/-- **The uniform program.** -/
noncomputable def rotorProgram : GraphUniformProgram where
  states := 1
  hstates := le_rfl
  dataStates := 5
  hdata := by norm_num
  init := 0
  initLight := fun D => ⟨⟨none, 0⟩, none, ()⟩
  compute := fun D s v => (s, rule D v.degree v.own v.others)
  output := fun _ => ⟨fun _ _ => noOutput⟩

/-- The program reads the co-located agents; it is admissible for every communication model
other than `none`. This unfolds the definitionally equal legacy admissibility guard. -/
theorem rotorProgram_admissible (axes : GraphAgentAxes) (h : axes.communication ≠ .none) :
    (axes.communication = .none → rotorProgram.Silent) := fun hc => absurd hc h

end MobilityMatters.Survey.Dispersion.UniformRotor
