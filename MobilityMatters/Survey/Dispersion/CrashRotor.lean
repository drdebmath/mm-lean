module

public import MobilityMatters.Survey.Dispersion.UniformRotorRun
public import MobilityMatters.Assemble.GraphAgents.Core

@[expose] public section

/-!
# A uniform crash-tolerant dispersion program: the parity rotor-router (6 Nov 2026)

One index-free program (`crashProgram`) for every team and every port-labelled graph, for the
**synchronous** scheduler with **at most one crash** (the crash variants of the family
`dispersion`: `crash`, `crash-grid`, `crash-grid-oriented`).  It uses one internal state,
eight values of carried data and the port register of the agent's memory; it reads the
labels of the co-located agents (unique labels) and nothing else of the instance.

**The parity bit.**  Every agent that follows the program flips a bit in every round, so in
round `t` every live agent shows the bit `t mod 2`.  A crashed agent is frozen with the bit
of its crash round, so it shows the wrong bit in every other round: an agent that sees a
co-located agent with the other bit knows that this agent has crashed (a *dead* agent, `Dd`).
The agents with the right bit are *live-looking*.

The agents play two roles (`CRole`), each with its parity bit:

* a **settled** agent never moves.  Its port register is the **rotor** of its node; it
  carries a **flag**, set when it has seen a dead agent at its node (the crashed agent never
  moves again, so the flag says "a frozen agent stands here");
* a **walker** carries a **ready** bit: it is not ready in the round it arrives at a node, and
  ready in every later round it spends there.

The rule (`crule`), read from the live-looking co-located agents:

* the node is **idle** (`Idle`) when a live-looking settled agent with the flag is there and no
  dead agent is visible: the frozen agent of the node looks live in this round, so nobody acts
  (walkers only become ready);
* otherwise, on a node with a live-looking settled agent, the ready walker with the smallest
  label leaves through the rotor, and the settled agent advances the rotor (one departure per
  round: a synchronous rotor-router);
* on a node without a live-looking settled agent, the walker with the smallest label
  **settles** there (rotor `0`), possibly beside the frozen agent -- an *heir* of a crashed
  settled agent.

A walker must spend two consecutive rounds at a node before it may leave, and the crashed
agent looks dead in one of them: so a walker never passes through the node of a crashed
settled agent without an heir settling there.  The correctness proof is in
`CrashRotorRun.lean`.
-/

namespace MobilityMatters.Survey.Dispersion.CrashRotor

open Classical
open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.UniformRotor (toPort noOutput)

/-! ## The roles and the memory -/

/-- The role of an agent, with its parity bit `p`: a walker (with its ready bit) or a
settled agent (with its flag). -/
inductive CRole where
  | walker (ready p : Bool)
  | settled (g p : Bool)
  deriving DecidableEq

/-- The code of a role in the carried data `Fin 8`. -/
def CRole.code : CRole → Fin 8
  | .walker false false => 0
  | .walker false true => 1
  | .walker true false => 2
  | .walker true true => 3
  | .settled false false => 4
  | .settled false true => 5
  | .settled true false => 6
  | .settled true true => 7

/-- The role a code stands for. -/
def croleOf (x : Fin 8) : CRole :=
  match x.val with
  | 0 => .walker false false
  | 1 => .walker false true
  | 2 => .walker true false
  | 3 => .walker true true
  | 4 => .settled false false
  | 5 => .settled false true
  | 6 => .settled true false
  | _ => .settled true true

@[simp] theorem croleOf_code (r : CRole) : croleOf r.code = r := by
  cases r with
  | walker a b => cases a <;> cases b <;> rfl
  | settled a b => cases a <;> cases b <;> rfl

/-- The parity bit of a role. -/
def CRole.par : CRole → Bool
  | .walker _ p => p
  | .settled _ p => p

/-- The role is settled. -/
def CRole.isS : CRole → Bool
  | .settled _ _ => true
  | .walker _ _ => false

/-- The role is a ready walker. -/
def CRole.isR : CRole → Bool
  | .walker r _ => r
  | .settled _ _ => false

/-- The flag of a settled agent. -/
def CRole.flag : CRole → Bool
  | .settled g _ => g
  | .walker _ _ => false

/-- The memory of an agent (its light): the port register, the code of its role and its
label. -/
abbrev CMem (D : ℕ) := GraphAgentMem 8 D

/-- The role of an agent. -/
def crole {D : ℕ} (m : CMem D) : CRole := croleOf m.mem.data

/-- The value of the port register (`0` when it is empty). -/
def crot {D : ℕ} (m : CMem D) : ℕ :=
  match m.mem.entry with
  | none => 0
  | some q => q.val

/-- The label read as a number. -/
def ckey {D : ℕ} (m : CMem D) : ℕ := m.label.getD 0

/-- The memory of role `r`, register `x` and label `l`. -/
def mkC (D : ℕ) (r : CRole) (x : ℕ) (l : Option ℕ) : CMem D :=
  ⟨⟨toPort D x, r.code⟩, l, ()⟩
@[simp] theorem crole_mkC (D : ℕ) (r : CRole) (x : ℕ) (l : Option ℕ) :
    crole (mkC D r x l) = r := by
  simp [crole, mkC]

@[simp] theorem label_mkC (D : ℕ) (r : CRole) (x : ℕ) (l : Option ℕ) : (mkC D r x l).label = l :=
  rfl

theorem crot_mkC_of_lt {D : ℕ} (r : CRole) {x : ℕ} (l : Option ℕ) (hx : x < D) :
    crot (mkC D r x l) = x := by
  simp [crot, mkC, toPort, hx]

theorem crot_mkC_zero (D : ℕ) (r : CRole) (l : Option ℕ) : crot (mkC D r 0 l) = 0 := by
  unfold crot mkC toPort
  split
  · rfl
  · rename_i heq; split at heq
    · simp at heq; obtain ⟨_, rfl⟩ := heq; rfl
    · simp at heq

theorem crot_lt_or {D : ℕ} (m : CMem D) : crot m < D ∨ crot m = 0 := by
  unfold crot
  cases m.mem.entry with
  | none => right; rfl
  | some q => left; exact q.isLt

theorem crot_mkC_crot {D : ℕ} (r : CRole) (m : CMem D) (l : Option ℕ) :
    crot (mkC D r (crot m) l) = crot m := by
  rcases crot_lt_or m with h | h
  · exact crot_mkC_of_lt r l h
  · rw [h]; exact crot_mkC_zero D r l

/-! ## What an agent reads in its view -/

section preds
variable {D : ℕ} (me : CMem D) (O : Multiset (CMem D))

/-- A **dead** agent is visible: a co-located agent shows the other parity bit. -/
def Dd : Prop := ∃ m ∈ O, (crole m).par ≠ (crole me).par

/-- A live-looking settled agent with the flag is at the node (the agent itself included). -/
def LG : Prop :=
  ((crole me).isS = true ∧ (crole me).flag = true) ∨
    ∃ m ∈ O, (crole m).par = (crole me).par ∧ (crole m).isS = true ∧ (crole m).flag = true

/-- The node is **idle**: a settled agent with the flag is there and no dead agent is visible,
so the frozen agent of the node looks live in this round. -/
def Idle : Prop := LG me O ∧ ¬ Dd me O

/-- A live-looking settled agent is among the co-located agents. -/
def LS : Prop := ∃ m ∈ O, (crole m).par = (crole me).par ∧ (crole m).isS = true

/-- A live-looking ready walker is among the co-located agents. -/
def RW : Prop := ∃ m ∈ O, (crole m).par = (crole me).par ∧ (crole m).isR = true

/-- The agent has the smallest label among the live-looking ready walkers. -/
def MinR : Prop :=
  ∀ m ∈ O, (crole m).par = (crole me).par → (crole m).isR = true → ckey me < ckey m

/-- The agent has the smallest label among the live-looking walkers. -/
def MinW : Prop :=
  ∀ m ∈ O, (crole m).par = (crole me).par → (crole m).isS = false → ckey me < ckey m

/-- The rotor of a live-looking settled agent of the node. -/
noncomputable def sRot : ℕ := if h : LS me O then crot (Classical.choose h) else 0

end preds

/-- If every live-looking settled memory among `O` is `M`, and there is one, the rotor read is
the rotor of `M`. -/
theorem sRot_eq {D : ℕ} {me : CMem D} {O : Multiset (CMem D)} {M : CMem D} (h : LS me O)
    (hall : ∀ m ∈ O, (crole m).par = (crole me).par → (crole m).isS = true → m = M) :
    sRot me O = crot M := by
  unfold sRot
  rw [dite_eq_left_of_eq_true (eq_true h)]
  obtain ⟨h1, h2, h3⟩ := Classical.choose_spec h
  rw [hall _ h1 h2 h3]

/-! ## The rule -/

/-- The **rule** of the program: the new memory and the action, from the degree of the
node, the agent's own memory and the memories of the co-located agents. -/
noncomputable def crule (D deg : ℕ) (me : CMem D) (O : Multiset (CMem D)) :
    CMem D × AgentAct (Fin D) :=
  match crole me with
  | .settled g p =>
    (mkC D (.settled (g || decide (Dd me O)) (!p))
      (if ¬ Idle me O ∧ RW me O then (crot me + 1) % deg else crot me) me.label, .stay)
  | .walker r p =>
    if Idle me O then (mkC D (.walker true (!p)) 0 me.label, .stay)
    else if LS me O then
      if r = true ∧ MinR me O then
        match toPort D (sRot me O) with
        | some q => (mkC D (.walker false (!p)) 0 me.label, .leave q)
        | none => (mkC D (.walker true (!p)) 0 me.label, .stay)
      else (mkC D (.walker true (!p)) 0 me.label, .stay)
    else if MinW me O then (mkC D (.settled (decide (Dd me O)) (!p)) 0 me.label, .stay)
    else (mkC D (.walker true (!p)) 0 me.label, .stay)

section cases
variable {D deg : ℕ} {me : CMem D} {O : Multiset (CMem D)}

theorem crule_settled {g p : Bool} (h : crole me = .settled g p) :
    crule D deg me O = (mkC D (.settled (g || decide (Dd me O)) (!p))
      (if ¬ Idle me O ∧ RW me O then (crot me + 1) % deg else crot me) me.label, .stay) := by
  unfold crule; rw [h]

theorem crule_walker_idle {r p : Bool} (h : crole me = .walker r p) (hi : Idle me O) :
    crule D deg me O = (mkC D (.walker true (!p)) 0 me.label, .stay) := by
  unfold crule; rw [h]; simp [hi]

theorem crule_walker_stay {r p : Bool} (h : crole me = .walker r p) (hi : ¬ Idle me O)
    (hs : LS me O) (hc : ¬ (r = true ∧ MinR me O)) :
    crule D deg me O = (mkC D (.walker true (!p)) 0 me.label, .stay) := by
  unfold crule; rw [h]; simp only [hi, hs, ↓reduceIte]; rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]

theorem crule_walker_leave {r p : Bool} {q : Fin D} (h : crole me = .walker r p)
    (hi : ¬ Idle me O) (hs : LS me O) (hr : r = true) (hm : MinR me O)
    (hq : toPort D (sRot me O) = some q) :
    crule D deg me O = (mkC D (.walker false (!p)) 0 me.label, .leave q) := by
  unfold crule; rw [h]; simp only [hi, hs, ↓reduceIte]; rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hr, hm⟩), hq]

theorem crule_walker_settle {r p : Bool} (h : crole me = .walker r p) (hi : ¬ Idle me O)
    (hs : ¬ LS me O) (hm : MinW me O) :
    crule D deg me O = (mkC D (.settled (decide (Dd me O)) (!p)) 0 me.label, .stay) := by
  unfold crule; rw [h]; simp only [hi, hs, hm, ↓reduceIte]

/-- **The outcomes of the rule for a walker**: it stays (and is ready), or it is ready, the
smallest live-looking ready walker of a node with a live-looking settled agent, and leaves
(not ready), or it settles on a node without a live-looking settled agent. -/
theorem crule_walker_cases {r p : Bool} (h : crole me = .walker r p) :
    crule D deg me O = (mkC D (.walker true (!p)) 0 me.label, .stay) ∨
    (r = true ∧ ¬ Idle me O ∧ LS me O ∧ MinR me O ∧ ∃ q, toPort D (sRot me O) = some q ∧
      crule D deg me O = (mkC D (.walker false (!p)) 0 me.label, .leave q)) ∨
    (¬ Idle me O ∧ ¬ LS me O ∧ MinW me O ∧
      crule D deg me O = (mkC D (.settled (decide (Dd me O)) (!p)) 0 me.label, .stay)) := by
  by_cases hi : Idle me O
  · exact Or.inl (crule_walker_idle h hi)
  by_cases hs : LS me O
  · by_cases hc : r = true ∧ MinR me O
    · rcases hq : toPort D (sRot me O) with _ | q
      · left; unfold crule; rw [h]; simp only [hi, hs, ↓reduceIte]; rw [ite_eq_left_of_eq_true _ _ (eq_true hc), hq]
      · exact Or.inr (Or.inl ⟨hc.1, hi, hs, hc.2, q, rfl, crule_walker_leave h hi hs hc.1 hc.2 hq⟩)
    · exact Or.inl (crule_walker_stay h hi hs hc)
  · by_cases hm : MinW me O
    · exact Or.inr (Or.inr ⟨hi, hs, hm, crule_walker_settle h hi hs hm⟩)
    · left; unfold crule; rw [h]; simp only [hi, hs, hm, ↓reduceIte]

end cases

theorem crule_label (D deg : ℕ) (me : CMem D) (O : Multiset (CMem D)) :
    (crule D deg me O).1.label = me.label := by
  rcases hr : crole me with ⟨r, p⟩ | ⟨g, p⟩
  · rcases crule_walker_cases (deg := deg) (O := O) hr with h | ⟨-, -, -, -, q, -, h⟩ |
      ⟨-, -, -, h⟩ <;> rw [h] <;> rfl
  · rw [crule_settled hr]; rfl

theorem crule_par (D deg : ℕ) (me : CMem D) (O : Multiset (CMem D)) :
    (crole (crule D deg me O).1).par = !(crole me).par := by
  rcases hr : crole me with ⟨r, p⟩ | ⟨g, p⟩
  · rcases crule_walker_cases (deg := deg) (O := O) hr with h | ⟨-, -, -, -, q, -, h⟩ |
      ⟨-, -, -, h⟩ <;> rw [h] <;> simp [CRole.par]
  · rw [crule_settled hr]; simp [CRole.par]

/-! ## The program -/

/-- **The uniform crash-tolerant program.** -/
noncomputable def crashProgram : GraphUniformProgram where
  states := 1
  hstates := le_rfl
  dataStates := 8
  hdata := by norm_num
  init := 0
  initLight := fun _ => ⟨⟨none, 0⟩, none, ()⟩
  compute := fun D s v => (s, crule D v.degree v.own v.others)
  output := fun _ => ⟨fun _ _ => noOutput⟩

/-- The program reads the co-located agents; it is admissible for every communication model
other than `none`. Stated unfolded: the legacy `GraphUniformProgram.Admissible axes` is by definition `axes.communication = .none → Silent` (task 89, off the legacy engine). -/
theorem crashProgram_admissible (axes : GraphAgentAxes) (h : axes.communication ≠ .none) :
    axes.communication = .none → crashProgram.Silent := fun hc => absurd hc h

end MobilityMatters.Survey.Dispersion.CrashRotor
