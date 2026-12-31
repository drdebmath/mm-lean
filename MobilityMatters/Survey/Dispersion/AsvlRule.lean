module

public import MobilityMatters.Survey.Dispersion.CoverDFS
public import MobilityMatters.Assemble.GraphAgents.Core

@[expose] public section

/-!
# Asvl: the rule layer (Shintaku, Sudo, Kakugawa, Masuzawa 2020) — 11 Nov 2026

The dispersion algorithm `Asvl` of [Shintaku2020Knowledge] (Algorithm 2), as one index-free
program of the engine with its record in the register: `O(log (k + Δ))` bits per agent, no
knowledge of `n`, `k`, `m`, `Δ`, synchronous agents, any start.  This file is the **rule layer**
(the record, the deterministic rule, its coding, the program); the proofs are planned in
`proof/dispersion-next-rows.md` §9.

The record (`Rec`): `mode` (leader, zombie, settled), `slot` (the round mod 4), `lv` (level),
`leader` (a label), `last` (the rotor of a settled agent: the port the DFS last left by),
`port` (the last arrival port of a leader), `pin` (the arrival port of the previous move).  An agent
is **stronger** than another when its `(lv, leader)` is lexicographically larger.

At a node, `amax` is the strongest leader if it is among the strongest agents of the node,
otherwise the settled agent (`Rule`):

* every leader other than `amax` becomes a zombie;
* a leader `amax` (with at least two agents at the node) raises its level when a zombie of its
  level is there; on an unsettled node, the zombie of smallest label settles as its minion; a
  weaker settled agent becomes its minion; it backtracks when its minion's `last` differs from its
  `port`; otherwise in slot `0` the group leaves by `port + 1` (and the minion records it);
* without a leader, the zombies leave by the settled agent's `last`: in slots `2, 3` when they are
  all weaker than it, in slot `2` when one has its level.

Determinism: `amax` and the settled agent are chosen by `Classical.choose` among the agents that
qualify (the invariants make them unique), the zombie that settles is the one of smallest label.
-/

namespace MobilityMatters.Survey.Dispersion.Asvl

open Classical
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.CoverDFS (oe od od_oe toAct arrN key noOutput size_pair_le)

/-! ## The record -/

/-- The mode of an agent. -/
inductive Mode where
  | L
  | Z
  | S
  deriving DecidableEq

/-- The natural-number code of a mode: `L ↦ 0`, `Z ↦ 1`, `S ↦ 2` (used to store the mode in the register). -/
def Mode.code : Mode → ℕ
  | .L => 0
  | .Z => 1
  | .S => 2

/-- Decodes a mode from its code: `0` is `L`, `1` is `Z`, every other value is `S`. Left inverse of `Mode.code` (`modeOf_code`). -/
def modeOf (x : ℕ) : Mode := if x = 0 then .L else if x = 1 then .Z else .S

@[simp] theorem modeOf_code (m : Mode) : modeOf m.code = m := by cases m <;> rfl

/-- The record of an agent kept in its register: `mode`, `slot` (round mod 4), `lv` (level), `leader` (label), `last` (rotor of a settled agent), `port` (last arrival port of a leader) and `pin` (arrival port of the previous move). Defaults describe a fresh leader. -/
structure Rec where
  mode : Mode := .L
  slot : ℕ := 0
  lv : ℕ := 0
  leader : ℕ := 0
  last : ℕ := 0
  port : Option ℕ := none
  pin : Option ℕ := none

/-! ## Strength -/

/-- `a` is **stronger** than `b`. -/
def Stronger (a b : Rec) : Prop := b.lv < a.lv ∨ (b.lv = a.lv ∧ b.leader < a.leader)

/-- `x` is among the strongest agents of `all`. -/
def IsMax (x : ℕ × Rec) (all : Multiset (ℕ × Rec)) : Prop := ∀ y ∈ all, ¬ Stronger y.2 x.2

/-- The view of an agent: itself and the co-located agents. -/
abbrev View := (ℕ × Rec) × Multiset (ℕ × Rec)

/-- All the agents of the node. -/
def View.all (v : View) : Multiset (ℕ × Rec) := v.1 ::ₘ v.2

/-- The strongest leader, if it is among the strongest agents. -/
noncomputable def amaxL (all : Multiset (ℕ × Rec)) : Option (ℕ × Rec) :=
  if h : ∃ x ∈ all, x.2.mode = .L ∧ IsMax x all then some (Classical.choose h) else none

/-- The settled agent of the node, if any. -/
noncomputable def settledOf (all : Multiset (ℕ × Rec)) : Option Rec :=
  if h : ∃ x ∈ all, x.2.mode = .S then some (Classical.choose h).2 else none

/-! ## The rule -/

/-- The port a leader uses: its arrival port if it just arrived, else its stored port. -/
def portOf (r : Rec) : ℕ := (r.pin.orElse fun _ => r.port).getD 0

/-- The new level of the leader `l` at the node: one more when an agent of its level other than
itself and the settled agent is there. -/
noncomputable def newLv (l : ℕ × Rec) (all : Multiset (ℕ × Rec)) : ℕ :=
  if ∃ z ∈ all, z.1 ≠ l.1 ∧ z.2.mode ≠ .S ∧ z.2.lv = l.2.lv then l.2.lv + 1 else l.2.lv

/-- The zombie of smallest label among the non-settled agents other than the leader `l`. -/
def IsChosen (me : ℕ × Rec) (l : ℕ × Rec) (all : Multiset (ℕ × Rec)) : Prop :=
  me.1 ≠ l.1 ∧ ∀ y ∈ all, y.1 ≠ l.1 → y.2.mode ≠ .S → y.1 ≠ me.1 → me.1 < y.1

/-- The move of the group of a leader `l` (with new level `lv'` and port `p`) at a node whose
settled agent is `s`. -/
def groupMove (deg : ℕ) (l : Rec) (lv' p : ℕ) (s : Rec) : Option ℕ :=
  if ¬ (s.lv = lv' ∧ s.leader = l.leader) then none
  else if p ≠ s.last then some p
  else if l.slot % 4 = 0 then some ((p + 1) % deg)
  else none

/-- The move of the zombies at a node without a leader, whose settled agent is `s`. -/
noncomputable def zombieMove (s : Rec) (all : Multiset (ℕ × Rec)) : Option ℕ :=
  if (∀ z ∈ all, z.2.mode ≠ .S → z.2.lv < s.lv) ∧ (s.slot % 4 = 2 ∨ s.slot % 4 = 3) then
    some s.last
  else if (∃ z ∈ all, z.2.mode ≠ .S ∧ z.2.lv = s.lv) ∧ s.slot % 4 = 2 then some s.last
  else none

/-- The bookkeeping of every round: the slot advances, `pin` is the arrival port of the move. -/
def tick (arr : ℕ → ℕ) (r : Rec) (mv : Option ℕ) : Rec :=
  { r with slot := (r.slot + 1) % 4, pin := mv.map arr }

/-- **The core of the rule**, on records in which every leader carries its own label. -/
noncomputable def ruleCore (deg : ℕ) (arr : ℕ → ℕ) (me : ℕ × Rec) (O : Multiset (ℕ × Rec)) :
    Rec × Option ℕ :=
  let all := me ::ₘ O
  let n := Multiset.card all
  let r := me.2
  match amaxL all, settledOf all with
  | some l, so =>
    let lv' := newLv l all
    let p := portOf l.2
    if r.mode = .S then
      -- the settled agent of the node
      if 2 ≤ n then
        if r.lv = lv' ∧ r.leader = l.2.leader then
          if p ≠ r.last then (tick arr r none, none)
          else if l.2.slot % 4 = 0 then (tick arr { r with last := (p + 1) % deg } none, none)
          else (tick arr r none, none)
        else (tick arr { r with lv := lv', leader := l.2.leader, last := p } none, none)
      else (tick arr r none, none)
    else if me.1 = l.1 then
      -- the leader `amax`
      let r' := { r with lv := lv', port := some p }
      if 2 ≤ n then
        match so with
        | none => (tick arr r' none, none)
        | some s => let mv := groupMove deg l.2 lv' p s; (tick arr r' mv, mv)
      else (tick arr r' none, none)
    else
      -- a zombie (possibly a leader killed in this round)
      if 2 ≤ n then
        match so with
        | none =>
          if IsChosen me l all then
            (tick arr { r with mode := .S, lv := lv', leader := l.2.leader, last := p } none, none)
          else (tick arr { r with mode := .Z } none, none)
        | some s =>
          let mv := groupMove deg l.2 lv' p s
          (tick arr { r with mode := .Z } mv, mv)
      else (tick arr { r with mode := .Z } none, none)
  | none, some s =>
    if r.mode = .S then (tick arr r none, none)
    else if 2 ≤ n then
      let mv := zombieMove s all
      (tick arr { r with mode := .Z } mv, mv)
    else (tick arr { r with mode := .Z } none, none)
  | none, none => (tick arr r none, none)

/-- The record as the rule reads it: a leader's `leader` field is its own label (the initial
record cannot hold the label, which is part of the instance). -/
def eff (x : ℕ × Rec) : ℕ × Rec :=
  (x.1, if x.2.mode = .L then { x.2 with leader := x.1 } else x.2)

/-- **The rule of Asvl**: the new record and the move of the agent `me`. -/
noncomputable def rule (deg : ℕ) (arr : ℕ → ℕ) (me : ℕ × Rec) (O : Multiset (ℕ × Rec)) :
    Rec × Option ℕ :=
  ruleCore deg arr (eff me) (O.map eff)

/-! ## The coding of the record -/

/-- The code of a mode, as an alias of `Mode.code`. -/
def mcode (m : Mode) : ℕ := m.code

/-- Encodes a record as one natural number by nested `Nat.pair` of its seven fields (optional ports through `oe`). -/
def enc (r : Rec) : ℕ :=
  Nat.pair (Nat.pair (Nat.pair r.mode.code r.slot) (Nat.pair r.lv r.leader))
    (Nat.pair r.last (Nat.pair (oe r.port) (oe r.pin)))

/-- Decodes a record from a natural number by nested `Nat.unpair` (optional ports through `od`, the mode through `modeOf`); inverse of `enc` (`dec_enc`). -/
def dec (x : ℕ) : Rec :=
  let a := (Nat.unpair x).1
  let b := (Nat.unpair x).2
  { mode := modeOf (Nat.unpair (Nat.unpair a).1).1
    slot := (Nat.unpair (Nat.unpair a).1).2
    lv := (Nat.unpair (Nat.unpair a).2).1
    leader := (Nat.unpair (Nat.unpair a).2).2
    last := (Nat.unpair b).1
    port := od (Nat.unpair (Nat.unpair b).2).1
    pin := od (Nat.unpair (Nat.unpair b).2).2 }

@[simp] theorem dec_enc (r : Rec) : dec (enc r) = r := by
  cases r
  simp [dec, enc, Nat.unpair_pair]

/-- A record whose fields are at most `V` (the mode code, the slot, the level, the label, the
ports) has a register of at most `8 size V` bits. -/
def Bounded (r : Rec) (V : ℕ) : Prop :=
  r.mode.code ≤ V ∧ r.slot ≤ V ∧ r.lv ≤ V ∧ r.leader ≤ V ∧ r.last ≤ V ∧ oe r.port ≤ V ∧
    oe r.pin ≤ V

/-- If every field of the record `r` is at most `V` (`Bounded r V`), then the bit size of `enc r` is at most `8 * Nat.size V`. -/
theorem size_enc_le (r : Rec) (V : ℕ) (h : Bounded r V) : Nat.size (enc r) ≤ 8 * Nat.size V := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  set B := Nat.size V
  have l : ∀ {x}, x ≤ V → Nat.size x ≤ B := fun hx => Nat.size_le_size hx
  have p := @size_pair_le
  unfold enc
  have a1 := p (l h1) (l h2)
  have a2 := p (l h3) (l h4)
  have a3 := p a1 a2
  have b1 := p (l h6) (l h7)
  have b2 := p ((l h5).trans (by omega : B ≤ 2 * B)) b1
  have := p a3 b2
  omega

/-! ## The program -/

/-- The action of an optional move. -/
def actOf : Option ℕ → AgentAct ℕ
  | some p => .leave p
  | none => .stay

/-- **The Asvl program**: one internal state, one value of carried data, the record in the
register (its own label is read from its light). -/
noncomputable def asvlProgram : GraphUniformProgram where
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
    (s, ⟨⟨none, 0⟩, v.own.label, enc out.1⟩, toAct D (actOf out.2))
  output := fun _ => ⟨fun _ _ => noOutput⟩

/-- The program is admissible for every communication model other than `none`. Stated unfolded: the legacy `GraphUniformProgram.Admissible axes` is by definition `axes.communication = .none → Silent` (task 89, off the legacy engine). -/
theorem asvlProgram_admissible (axes : GraphAgentAxes) (h : axes.communication ≠ .none) :
    axes.communication = .none → asvlProgram.Silent := fun hc => absurd hc h

end MobilityMatters.Survey.Dispersion.Asvl
