module

public import MobilityMatters.Techniques.GraphDFS.IDDFSRun
public import MobilityMatters.Survey.Dispersion.IDDFSCode

@[expose] public section

/-!
# Dispersion from any start followed by a maximal independent set: the program (hub task 2007)

**An own program, not a formalisation of the algorithm of [Kshemkalyani2024AgentLE] §5.** It
proves the *result* of [Kshemkalyani2024AgentLE] Theorem 20 (PDF p. 22: from any start, `k = n`,
an MIS in `O(n Δ)` rounds with `O(n log n)` bits).  Design approved by the coordinator on
4 Dec 2026 (Step 1 contract on task 2007).

Every agent keeps a record `MSt` and a global round counter modulo 3 (`slot`); the timing is
synchronous and every agent acts from round 0, so all agents agree on the slot.

* **Dispersion layer** (`dd`, the record of the ID-DFS walker of `Survey/Dispersion/IDDFS.lean`):
  in the rounds of slot 0 every agent applies `IDDFS.rule` to the dispersion parts of the
  co-located agents; in slots 1 and 2 the unsettled agents (the walkers) stay.  Every settled
  agent is at home in every round of slot 0, so the slot-0 rounds of a run form a run of the
  ID-DFS walker, which disperses the agents.
* **Probes**: a settled, undecided agent may leave in slot 1 by a port `p` of its node
  (remembering the port back, `back`), reads the agents of the neighbour in slot 2 and returns.
  The **owner** of a node is the settled agent there that is not away (`owner`).
* **Schedule**: whether an undecided agent probes in a cycle (three rounds) is decided by one bit
  of its label: the bit `rj`, flipped when the phase bit `ph` is set (`probes`).  The pairs
  `(rj, ph)` run through the blocks `(0,f),(0,t),...,(rb,f),(rb,t)` of growing length (`tick`),
  the same for every undecided agent, so two neighbours with different labels meet: in some cycle
  one probes the other while the other stays at home.
* **Learning**: an undecided agent learns, port by port in increasing order, whether the owner of
  the neighbour has a lower label (`known`, `ok`), from its own probes (`seeOwner`) and from the
  probes of its neighbours (`hear`: a visitor's `back` is the port towards it).
* **Decision** (greedy by label, top-down): an agent becomes **white** when it sees a black owner,
  and **black** when every port is `ok`, i.e. every neighbour has a lower label or is white
  (`allOk`).  Once every port is known, it polls the pending ports (higher labels, not yet seen
  white) in round-robin order (`nextPending`).  Decided agents stay at home for good.

The register holds `enc` of the record: a code that reads neither the degree bound nor the label
space (`IDDFSCode.stEnc` for the walker part).

| object | Lean name | status |
|---|---|---|
| the record and its code | `MSt`, `enc`, `dec` | DEFINED |
| the rule and the program | `rule`, `disperseMIS` | DEFINED |
| the abstract synchronous run | `DRun` | DEFINED |
| dispersion, learning, decision, the final round | `DRun.Dispersed`, `DRun.AllKnown`, `DRun.Final` | DEFINED |
-/

namespace MobilityMatters.Survey.MisAgents.Program

open Classical
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion
open MobilityMatters.Survey.Dispersion.IDDFS (St nb rv mv)
open MobilityMatters.Survey.Dispersion.CoverDFS (be bd toAct arrN key noOutput)
open MobilityMatters.Survey.Dispersion.UniformRotor (PAdj)
open MobilityMatters.Survey.Dispersion.IDDFSCode (stEnc stDec)

/-! ## The record -/

/-- The colour of an agent: undecided, in the set (black) or out of it (white). -/
inductive Col
  | undec
  | black
  | white
  deriving DecidableEq

/-- **The record of an agent.** -/
structure MSt where
  /-- the record of the ID-DFS walker -/
  dd : St := {}
  /-- the round modulo 3 -/
  slot : ℕ := 0
  /-- the schedule: the block, the bit inside the block, the phase -/
  rb : ℕ := 0
  rj : ℕ := 0
  ph : Bool := false
  /-- the colour -/
  col : Col := .undec
  /-- away on a probe, and the port back -/
  away : Bool := false
  back : ℕ := 0
  /-- the port of the last probe -/
  ptr : ℕ := 0
  /-- the ports whose neighbour is known, and the ports that are `ok` (lower label, or white) -/
  known : ℕ := 0
  ok : ℕ := 0
  deriving DecidableEq

/-! ## The code of the record -/

/-- The code of a colour. -/
def colE : Col → ℕ
  | .undec => 0
  | .black => 1
  | .white => 2

/-- The colour a number stands for. -/
def colD : ℕ → Col
  | 1 => .black
  | 2 => .white
  | _ => .undec

/-- **The code of the record.** -/
def enc (s : MSt) : ℕ :=
  Nat.pair (stEnc s.dd)
    (Nat.pair (Nat.pair s.slot (Nat.pair s.rb (Nat.pair s.rj (be s.ph))))
      (Nat.pair (Nat.pair (colE s.col) (be s.away))
        (Nat.pair s.back (Nat.pair s.ptr (Nat.pair s.known s.ok)))))

/-- The record a number stands for. -/
def dec (x : ℕ) : MSt :=
  let r := (Nat.unpair x).2
  let a := (Nat.unpair r).1
  let b := (Nat.unpair r).2
  let c := (Nat.unpair b).2
  let d := (Nat.unpair c).2
  { dd := stDec (Nat.unpair x).1
    slot := (Nat.unpair a).1
    rb := (Nat.unpair (Nat.unpair a).2).1
    rj := (Nat.unpair (Nat.unpair (Nat.unpair a).2).2).1
    ph := bd (Nat.unpair (Nat.unpair (Nat.unpair a).2).2).2
    col := colD (Nat.unpair (Nat.unpair b).1).1
    away := bd (Nat.unpair (Nat.unpair b).1).2
    back := (Nat.unpair c).1
    ptr := (Nat.unpair d).1
    known := (Nat.unpair (Nat.unpair d).2).1
    ok := (Nat.unpair (Nat.unpair d).2).2 }

/-! ## The parts of the rule -/

/-- The next slot. -/
def nextSlot (s : ℕ) : ℕ := (s + 1) % 3

/-- **The schedule moves on** at the end of a cycle: the phase flips; after the second phase the
bit moves on, and after the last bit of the block a longer block starts. -/
def tick (s : MSt) : MSt :=
  if s.ph then
    (if s.rj < s.rb then { s with ph := false, rj := s.rj + 1 }
     else { s with ph := false, rb := s.rb + 1, rj := 0 })
  else { s with ph := true }

/-- **An agent with label `x` probes in the current cycle** when the bit `rj` of its label,
flipped by the phase, is set. -/
def probes (x : ℕ) (s : MSt) : Bool := Bool.xor (x.testBit s.rj) s.ph

/-- The least port below `deg` whose bit in `m` is clear. -/
def firstClear (deg m : ℕ) : Option ℕ :=
  ((List.range deg).filter (fun p => !m.testBit p)).head?

/-- A port is **pending**: known (a higher label) and not yet `ok`. -/
def pending (s : MSt) (p : ℕ) : Bool := s.known.testBit p && !s.ok.testBit p

/-- The next pending port after `ptr`, cyclically. -/
def nextPending (deg : ℕ) (s : MSt) : Option ℕ :=
  match ((List.range deg).filter (fun p => decide (s.ptr < p) && pending s p)).head? with
  | some p => some p
  | none => ((List.range deg).filter (pending s)).head?

/-- **The port to probe**: the least unknown port, else the next pending port. -/
def target (deg : ℕ) (s : MSt) : Option ℕ :=
  match firstClear deg s.known with
  | some p => some p
  | none => nextPending deg s

/-- Every port below `deg` is `ok`. -/
def allOk (deg : ℕ) (s : MSt) : Bool := (List.range deg).all (fun p => s.ok.testBit p)

/-- **The owner** of the node among the co-located agents: a settled agent that is not away. -/
noncomputable def owner (O : Multiset (ℕ × MSt)) : Option (ℕ × MSt) :=
  if h : ∃ a ∈ O, a.2.dd.set = true ∧ a.2.away = false then some (Classical.choose h) else none

/-- A **visitor**: a settled agent away on a probe. -/
def IsVisitor (a : ℕ × MSt) : Prop := a.2.dd.set = true ∧ a.2.away = true

/-- The bitmask of the ports below `deg` that satisfy `P`. -/
noncomputable def maskOf (deg : ℕ) (P : ℕ → Prop) : ℕ :=
  ∑ p ∈ (Finset.range deg).filter P, 2 ^ p

/-- **What a probe reads** at the neighbour through the port `ptr`: a black owner makes the agent
white; an owner with a lower label, or a white one, makes the port `ok`; an undecided owner with
a higher label makes it known (pending); no owner, nothing. -/
def seeOwner (x : ℕ) (s : MSt) : Option (ℕ × MSt) → MSt
  | none => s
  | some (y, o) =>
    if o.col = .black then { s with col := .white }
    else if y < x ∨ o.col = .white then
      { s with known := s.known ||| 2 ^ s.ptr, ok := s.ok ||| 2 ^ s.ptr }
    else { s with known := s.known ||| 2 ^ s.ptr }

/-- **What an agent at home hears** from the visitors (undecided agents of the neighbours): the
port `back` of a visitor leads to it; it is `ok` when the visitor's label is lower. -/
noncomputable def hear (deg x : ℕ) (s : MSt) (O : Multiset (ℕ × MSt)) : MSt :=
  { s with
    known := s.known ||| maskOf deg (fun q => ∃ a ∈ O, IsVisitor a ∧ a.2.back = q)
    ok := s.ok ||| maskOf deg (fun q => ∃ a ∈ O, IsVisitor a ∧ a.2.back = q ∧ a.1 < x) }

/-- **The step of a settled undecided agent at home in slot 1**: black when every port is `ok`;
otherwise, in a cycle in which it probes, it leaves by the target port. -/
def goOut (deg : ℕ) (arr : ℕ → ℕ) (x : ℕ) (s : MSt) : MSt × AgentAct ℕ :=
  if allOk deg s then ({ s with col := .black }, .stay)
  else if probes x s then
    match target deg s with
    | some p => ({ s with away := true, back := arr p, ptr := p }, .leave p)
    | none => (s, .stay)
  else (s, .stay)

/-! ## The rule -/

/-- **The rule**: from the degree of the node, its arrival ports (as numbers), the agent's label
and record, and the labels and records of the co-located agents.

* slot 0: the walker's rule on the dispersion parts (a settled agent flips its parity and stays);
* slots 1, 2, an unsettled agent: it stays (the schedule ticks at the end of the cycle);
* a decided agent: it stays;
* slot 1, a settled undecided agent: `goOut`;
* slot 2, away: it reads the owner (`seeOwner`) and returns by `back`; at home: `hear`. -/
noncomputable def rule (deg : ℕ) (arr : ℕ → ℕ) (me : ℕ × MSt) (O : Multiset (ℕ × MSt)) :
    MSt × AgentAct ℕ :=
  let s := me.2
  let s1 := { s with slot := nextSlot s.slot }
  if s.slot = 0 then
    let r := IDDFS.rule deg arr (me.1, s.dd) (O.map (fun a => (a.1, a.2.dd)))
    ({ s1 with dd := r.1 }, r.2)
  else if s.dd.set = false then
    (if s.slot = 2 then tick s1 else s1, .stay)
  else if s.col ≠ .undec then (s1, .stay)
  else if s.slot = 1 then goOut deg arr me.1 s1
  else if s.away then (tick { seeOwner me.1 s1 (owner O) with away := false }, .leave s.back)
  else (tick (hear deg me.1 s1 O), .stay)

/-! ## The program -/

/-- The output of an agent: its flag says whether it is black. -/
def outOf (s : MSt) : AgentOutput := { noOutput with flag := some (decide (s.col = .black)) }

/-- **The program**: one internal state, one value of carried data, the record in the register. -/
noncomputable def disperseMIS : GraphUniformProgram where
  states := 1
  hstates := le_rfl
  dataStates := 1
  hdata := le_rfl
  usesReg := true
  init := 0
  initLight := fun _ => ⟨⟨none, 0⟩, none, enc {}⟩
  compute := fun D s v =>
    let out := rule v.degree (arrN D v.arrival) (key v.own, dec v.own.reg)
      (v.others.map (fun m => (key m, dec m.reg)))
    (s, ⟨⟨none, 0⟩, v.own.label, enc out.1⟩, toAct D out.2)
  output := fun _ => ⟨fun _ v => outOf (dec v.own.reg)⟩

/-! ## The abstract run -/

variable {n D k : ℕ}

/-- What an agent reads of the co-located agents: their labels and records. -/
noncomputable def mobs (lab : Fin k → ℕ) (pos : Fin k → Fin n) (rc : Fin k → MSt) (i : Fin k) :
    Multiset (ℕ × MSt) :=
  (Finset.univ.filter (fun a => a ≠ i ∧ pos a = pos i)).val.map (fun a => (lab a, rc a))

/-- The outcome of the rule for the agent `i`. -/
noncomputable def mout (G : PortGraph (Fin n) D) (lab : Fin k → ℕ) (pos : Fin k → Fin n)
    (rc : Fin k → MSt) (i : Fin k) : MSt × AgentAct ℕ :=
  rule (G.degree (pos i)) (rv G (pos i)) (lab i, rc i) (mobs lab pos rc i)

/-- **A synchronous run of the rule** from any start, with no faults, on a port graph with no
loops, distinct labels below `k + k²` (the label space `powTeam 2`). -/
structure DRun (n D k : ℕ) where
  G : PortGraph (Fin n) D
  pos : ℕ → Fin k → Fin n
  rc : ℕ → Fin k → MSt
  lab : Fin k → ℕ
  hlab : Function.Injective lab
  hlabk : ∀ a, lab a < k + k ^ 2
  hstep : ∀ t i,
    pos (t + 1) i = mv G (pos t i) (mout G lab (pos t) (rc t) i).2 ∧
    rc (t + 1) i = (mout G lab (pos t) (rc t) i).1
  hinit : ∀ i, rc 0 i = {}
  hloop : ∀ v q, q < G.degree v → nb G v q ≠ v
  hkn : k ≤ n
  hconn : ∀ u v, Relation.ReflTransGen (PAdj G) u v

namespace DRun

variable (R : DRun n D k)

/-- The largest degree of the graph. -/
def maxDeg : ℕ := Finset.univ.sup (fun v => R.G.degree v)

/-- **Dispersed in round `T0`**: a round of slot 0 in which every agent is settled, on distinct
nodes. -/
def Dispersed (T0 : ℕ) : Prop :=
  T0 % 3 = 0 ∧ (∀ a, (R.rc T0 a).dd.set = true) ∧ ∀ a b, R.pos T0 a = R.pos T0 b → a = b

/-- **Every port known in round `T1`**: a round of slot 0 in which every undecided agent knows
every port of its node. -/
def AllKnown (T1 : ℕ) : Prop :=
  T1 % 3 = 0 ∧ ∀ a, (R.rc T1 a).col = .undec →
    ∀ p, p < R.G.degree (R.pos T1 a) → (R.rc T1 a).known.testBit p = true

/-- **The goal from round `T`**: positions and colours frozen, every agent decided, on distinct
nodes, the black agents pairwise non-adjacent, and every white agent next to a black one. -/
def Final (T : ℕ) : Prop :=
  (∀ t, T ≤ t → ∀ a, R.pos t a = R.pos T a ∧ (R.rc t a).col = (R.rc T a).col) ∧
  (∀ a, (R.rc T a).col ≠ .undec) ∧
  (∀ a b, R.pos T a = R.pos T b → a = b) ∧
  (∀ a b, a ≠ b → PAdj R.G (R.pos T a) (R.pos T b) → (R.rc T a).col = .black →
    (R.rc T b).col ≠ .black) ∧
  (∀ a, (R.rc T a).col = .white →
    ∃ b, PAdj R.G (R.pos T a) (R.pos T b) ∧ (R.rc T b).col = .black)

end DRun

/-- The slot stays below `3`. -/
theorem nextSlot_lt (s : ℕ) : nextSlot s < 3 := Nat.mod_lt _ (by norm_num)

end MobilityMatters.Survey.MisAgents.Program
