module

public import MobilityMatters.Assemble.GraphAgents.Core

@[expose] public section

/-!
# A linear-time rooted dispersion program: the covering DFS (6 Nov 2026)

One index-free program (`coverProgram`) with a **register** (`usesReg := true`, the widened
engine of 6 Nov 2026) for rooted synchronous dispersion in `O(k)` rounds with `O(log (k + Δ))`
bits per agent.  It is a group DFS with **parallel probing** in which a constant fraction of
the visited nodes is left **empty** and **covered** by an oscillating settler, so that the group
keeps many probers:

* the group of unsettled (*free*) agents stands on the DFS head and probes, in one batch of
  four rounds, the next `F` ports of the head (`F` the number of free agents): the agent of
  rank `r` (by label among the free agents) probes the port `base + r`, stays two rounds on the
  neighbour, and comes back;
* a neighbour is **visited** exactly when the prober saw a *settled* agent there in one of the
  two rounds (`St.set`);
* the group moves to the smallest unvisited port of the batch (a **forward** move), or, when
  the ports of the head are exhausted, back through the parent port (a **backward** move);
* when the group moves forward from a settled node `x` whose settler covers nothing yet, the new
  node is left **empty** and `x`'s settler starts to **cover** it: it stands on its home in the
  rounds `≡ 0, 1, 3 (mod 4)` and on the covered child in the rounds `≡ 2 (mod 4)`, so a prober
  (on the neighbour in the rounds `≡ 1, 2`) sees a settled agent on both; otherwise the agent of
  smallest label settles on the new node;
* the DFS stops when the free agents are exactly as many as the empty nodes; then the group
  walks the DFS walk **backwards** (`tour`, the modes `2` and `3`), with the pointers the
  settlers stored (the last child `lc`, the previous sibling `ps`, the parent port `par`, and
  for an empty child the coverer's copies `lcu` and `pu`), and drops one agent on every empty
  node; a coverer whose child is filled stops (`stp`).

Every settled node with a child covers its first child, so the depth of the DFS tree is at most
twice the number of empty nodes, and the free agents are never fewer than the empty nodes: the
probes that hit visited nodes (each between a node and one of its ancestors) cost `O(k)` batches
in total.  The proofs are in `CoverDFSAbs.lean` (the abstract cycle machine) and
`CoverDFSSim.lean` (the engine rounds); the rows are in `CoverDFSRows.lean`.

The memory of an agent is its record `St`, encoded in its register (`enc`); every field is a
port, a counter up to `k`, or a flag, so the register has `O(log (k + Δ))` bits
(`size_enc_le`).
-/

namespace MobilityMatters.Survey.Dispersion.CoverDFS

open Classical
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents

/-! ## The record -/

/-- The **record** of an agent: its clock (the round modulo four), whether it is settled, the
fields of a settler (parent port, previous-sibling port, last-child port, covered child, the
covered child's last child and parent port, stopped), the fields of the group (mode, scan base,
count of empty nodes, last child of the head, deposit, tour pointer, parent port of an empty
head) and the fields of a prober (probed port, return port, observation). -/
structure St where
  clk : ℕ := 0
  set : Bool := false
  par : Option ℕ := none
  ps : Option ℕ := none
  lc : Option ℕ := none
  cov : Option ℕ := none
  lcu : Option ℕ := none
  pu : Option ℕ := none
  stp : Bool := false
  mode : ℕ := 0
  base : ℕ := 0
  cnt : ℕ := 0
  lcH : Option ℕ := none
  dep : Option (Option ℕ) := none
  ptr : Option ℕ := none
  pH : Option ℕ := none
  pp : Option ℕ := none
  rp : ℕ := 0
  ob : Bool := false
  deriving DecidableEq

/-! ## The encoding in the register -/

/-- An optional number, as a number. -/
def oe : Option ℕ → ℕ
  | none => 0
  | some v => v + 1

/-- The optional number a number stands for. -/
def od : ℕ → Option ℕ
  | 0 => none
  | v + 1 => some v

/-- `od` undoes `oe`: decoding the number that encodes an optional number gives it back. -/
@[simp] theorem od_oe (o : Option ℕ) : od (oe o) = o := by cases o <;> rfl

/-- An optional optional number, as a number. -/
def ooe : Option (Option ℕ) → ℕ
  | none => 0
  | some o => oe o + 1

/-- The optional optional number a number stands for. -/
def ood : ℕ → Option (Option ℕ)
  | 0 => none
  | v + 1 => some (od v)

/-- `ood` undoes `ooe`: decoding the number that encodes an optional optional number gives it
back. -/
@[simp] theorem ood_ooe (o : Option (Option ℕ)) : ood (ooe o) = o := by
  cases o <;> simp [ooe, ood]

/-- A flag, as a number. -/
def be : Bool → ℕ
  | false => 0
  | true => 1

/-- The flag a number stands for. -/
def bd (x : ℕ) : Bool := x != 0

/-- `bd` undoes `be`: decoding the number that encodes a flag gives it back. -/
@[simp] theorem bd_be (b : Bool) : bd (be b) = b := by cases b <;> rfl

/-- **The encoding of a record** in the register: nested pairs (`Nat.pair`) of depth six. -/
def enc (s : St) : ℕ :=
  Nat.pair
    (Nat.pair (Nat.pair s.clk (be s.set))
      (Nat.pair (Nat.pair (oe s.par) (oe s.ps)) (Nat.pair (oe s.lc) (oe s.cov))))
    (Nat.pair
      (Nat.pair (Nat.pair (oe s.lcu) (oe s.pu)) (Nat.pair (be s.stp) s.mode))
      (Nat.pair
        (Nat.pair (Nat.pair s.base s.cnt) (Nat.pair (oe s.lcH) (ooe s.dep)))
        (Nat.pair (Nat.pair (oe s.ptr) (oe s.pH)) (Nat.pair (oe s.pp) (Nat.pair s.rp (be s.ob))))))

/-- **The record a register stands for.** -/
def dec (x : ℕ) : St :=
  let a := (Nat.unpair x).1
  let r := (Nat.unpair x).2
  let a1 := (Nat.unpair a).1
  let a2 := (Nat.unpair a).2
  let c := (Nat.unpair r).1
  let r2 := (Nat.unpair r).2
  let d := (Nat.unpair r2).1
  let e := (Nat.unpair r2).2
  { clk := (Nat.unpair a1).1
    set := bd (Nat.unpair a1).2
    par := od (Nat.unpair (Nat.unpair a2).1).1
    ps := od (Nat.unpair (Nat.unpair a2).1).2
    lc := od (Nat.unpair (Nat.unpair a2).2).1
    cov := od (Nat.unpair (Nat.unpair a2).2).2
    lcu := od (Nat.unpair (Nat.unpair c).1).1
    pu := od (Nat.unpair (Nat.unpair c).1).2
    stp := bd (Nat.unpair (Nat.unpair c).2).1
    mode := (Nat.unpair (Nat.unpair c).2).2
    base := (Nat.unpair (Nat.unpair d).1).1
    cnt := (Nat.unpair (Nat.unpair d).1).2
    lcH := od (Nat.unpair (Nat.unpair d).2).1
    dep := ood (Nat.unpair (Nat.unpair d).2).2
    ptr := od (Nat.unpair (Nat.unpair e).1).1
    pH := od (Nat.unpair (Nat.unpair e).1).2
    pp := od (Nat.unpair (Nat.unpair e).2).1
    rp := (Nat.unpair (Nat.unpair (Nat.unpair e).2).2).1
    ob := bd (Nat.unpair (Nat.unpair (Nat.unpair e).2).2).2 }

/-- **`dec` is a left inverse of `enc`**: decoding the register of a record gives the record
back, field by field (by `Nat.unpair_pair` and the three round-trip lemmas above). -/
@[simp] theorem dec_enc (s : St) : dec (enc s) = s := by
  cases s
  simp [dec, enc, Nat.unpair_pair]

/-! ## The size of the register -/

/-- `size (pair a b) ≤ 2 · max (size a) (size b)`. -/
theorem size_pair_le {a b B : ℕ} (ha : Nat.size a ≤ B) (hb : Nat.size b ≤ B) :
    Nat.size (Nat.pair a b) ≤ 2 * B := by
  rw [Nat.size_le]
  have h1 : a < 2 ^ B := Nat.size_le.mp ha
  have h2 : b < 2 ^ B := Nat.size_le.mp hb
  have h3 : max a b + 1 ≤ 2 ^ B := by omega
  calc Nat.pair a b < (max a b + 1) ^ 2 := Nat.pair_lt_max_add_one_sq a b
    _ ≤ (2 ^ B) ^ 2 := Nat.pow_le_pow_left h3 2
    _ = 2 ^ (2 * B) := by rw [← pow_mul, mul_comm]

/-- A number at most `V` has at most as many bits as any bound `B` on the bits of `V`
(monotonicity of `Nat.size`).  Used for each field in `size_enc_le`. -/
theorem size_le_of_le {x V B : ℕ} (hx : x ≤ V) (hV : Nat.size V ≤ B) : Nat.size x ≤ B :=
  (Nat.size_le_size hx).trans hV

/-- The fields of a record, as numbers, are at most `V`. -/
def Bounded (s : St) (V : ℕ) : Prop :=
  s.clk ≤ V ∧ be s.set ≤ V ∧ oe s.par ≤ V ∧ oe s.ps ≤ V ∧ oe s.lc ≤ V ∧ oe s.cov ≤ V ∧
    oe s.lcu ≤ V ∧ oe s.pu ≤ V ∧ be s.stp ≤ V ∧ s.mode ≤ V ∧ s.base ≤ V ∧ s.cnt ≤ V ∧
    oe s.lcH ≤ V ∧ ooe s.dep ≤ V ∧ oe s.ptr ≤ V ∧ oe s.pH ≤ V ∧ oe s.pp ≤ V ∧ s.rp ≤ V ∧
    be s.ob ≤ V

/-- **The register of a record whose fields are at most `V` has at most `64 · size V` bits.** -/
theorem size_enc_le (s : St) (V : ℕ) (h : Bounded s V) :
    Nat.size (enc s) ≤ 64 * Nat.size V := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19⟩ := h
  set B := Nat.size V
  have l : ∀ {x}, x ≤ V → Nat.size x ≤ B := fun hx => size_le_of_le hx le_rfl
  have p1 : ∀ {a b B'}, Nat.size a ≤ B' → Nat.size b ≤ B' → Nat.size (Nat.pair a b) ≤ 2 * B' :=
    fun ha hb => size_pair_le ha hb
  have up : ∀ {x B' C}, Nat.size x ≤ B' → B' ≤ C → Nat.size x ≤ C := fun h1 h2 => h1.trans h2
  unfold enc
  refine up (p1 (B' := 32 * B) ?_ ?_) (by omega)
  · refine up (p1 (B' := 4 * B) ?_ ?_) (by omega)
    · exact up (p1 (B' := B) (l h1) (l h2)) (by omega)
    · exact up (p1 (B' := 2 * B) (p1 (B' := B) (l h3) (l h4)) (p1 (B' := B) (l h5) (l h6)))
        (by omega)
  · refine up (p1 (B' := 16 * B) ?_ ?_) (by omega)
    · refine up (p1 (B' := 2 * B) ?_ ?_) (by omega)
      · exact p1 (B' := B) (l h7) (l h8)
      · exact p1 (B' := B) (l h9) (l h10)
    · refine up (p1 (B' := 8 * B) ?_ ?_) (by omega)
      · refine up (p1 (B' := 2 * B) ?_ ?_) (by omega)
        · exact p1 (B' := B) (l h11) (l h12)
        · exact p1 (B' := B) (l h13) (l h14)
      · refine up (p1 (B' := 4 * B) ?_ ?_) (by omega)
        · exact up (p1 (B' := B) (l h15) (l h16)) (by omega)
        · exact up (p1 (B' := 2 * B) (up (l h17) (by omega)) (p1 (B' := B) (l h18) (l h19)))
            (by omega)

/-! ## What an agent reads of the co-located agents

An agent is read as its **key** (its label) and its record. -/

/-- An agent as the rule reads it: its key and its record. -/
abbrev Ag := ℕ × St

/-- The number of free agents among `all`. -/
noncomputable def Fc (all : Multiset Ag) : ℕ := (all.filter (fun a => a.2.set = false)).card

/-- The **rank** of `me` among the free agents of `all`: the number of free agents of smaller
key. -/
noncomputable def rk (me : Ag) (all : Multiset Ag) : ℕ :=
  (all.filter (fun a => a.2.set = false ∧ a.1 < me.1)).card

/-- A settled agent of `O`, if there is one. -/
noncomputable def sOf (O : Multiset Ag) : Option St :=
  if h : ∃ a ∈ O, a.2.set = true then some (Classical.choose h).2 else none

/-- A **visitor** of `O`: a settled agent that covers a child and has not stopped. -/
noncomputable def vOf (O : Multiset Ag) : Option St :=
  if h : ∃ a ∈ O, a.2.set = true ∧ a.2.cov.isSome = true ∧ a.2.stp = false then
    some (Classical.choose h).2 else none

/-- A free agent of `O`, if there is one. -/
noncomputable def fOf (O : Multiset Ag) : Option St :=
  if h : ∃ a ∈ O, a.2.set = false then some (Classical.choose h).2 else none

/-- The ports the probers of `all` found **unvisited**. -/
noncomputable def uSet (all : Multiset Ag) : Finset ℕ :=
  (all.filterMap (fun a => if a.2.set = false ∧ a.2.ob = false then a.2.pp else none)).toFinset

/-- The smallest port the probers found unvisited. -/
noncomputable def minU (all : Multiset Ag) : Option ℕ :=
  if h : (uSet all).Nonempty then some ((uSet all).min' h) else none

/-- The forward move of the group of `O` (scanning), if any. -/
noncomputable def fwdOf (O : Multiset Ag) : Option ℕ :=
  match fOf O with
  | some g => if g.mode = 1 then minU O else none
  | none => none

/-- The parent port of an empty head, as a free agent of `all` read it off the coverer. -/
noncomputable def gpH (all : Multiset Ag) : Option ℕ :=
  if h : ∃ a ∈ all, a.2.set = false ∧ a.2.pH.isSome = true then (Classical.choose h).2.pH
  else none

/-- The free agents that stay on the head while the others probe: one (the agent of rank `0`)
when the head is empty, so that it meets the coverer; none otherwise. -/
def eOf (s0 : Option St) : ℕ := if s0.isSome = true then 0 else 1

/-! ## The rule -/

/-- The clock advances. -/
def tick (s : St) : St := { s with clk := (s.clk + 1) % 4 }

/-- A settler's record, with clock `c`. -/
def mkSet (c : ℕ) (par ps : Option ℕ) (stp : Bool) : St :=
  { clk := c, set := true, par := par, ps := ps, stp := stp }

/-- **The rule of a settled agent.**

* round `≡ 0`: it takes the deposit of the group (the last child of its empty covered child);
* round `≡ 1`: a covering settler that has not stopped leaves to its covered child;
* round `≡ 2`: it comes back, and stops if it saw a settled agent on the child (a filler);
* round `≡ 3`: when the group on its node moves forward through `q`, `q` is its last child, and
  its covered child if it covered none. -/
noncomputable def setRule (arr : ℕ → ℕ) (s : St) (O : Multiset Ag) : St × AgentAct ℕ :=
  match s.clk with
  | 0 => ((match (fOf O).bind St.dep with
          | some v => { tick s with lcu := v }
          | none => tick s), .stay)
  | 1 => (tick s, if s.cov.isSome = true ∧ s.stp = false then .leave (s.cov.getD 0) else .stay)
  | 2 => if s.cov.isSome = true ∧ s.stp = false then
          ({ tick s with stp := decide (∃ a ∈ O, a.2.set = true) }, .leave (s.pu.getD 0))
        else (tick s, .stay)
  | _ => ((match fwdOf O with
          | some q => if s.cov.isSome = true then { tick s with lc := some q }
                      else { tick s with lc := some q, cov := some q, pu := some (arr q) }
          | none => tick s), .stay)

/-- A free agent that does not probe in this cycle. -/
def idle (s : St) : St := { tick s with mode := 1, pp := none, dep := none }

/-- **A probe** of the port `p`, when the head has it. -/
def probe (deg : ℕ) (arr : ℕ → ℕ) (s : St) (p : ℕ) : St × AgentAct ℕ :=
  if p < deg then
    ({ tick s with mode := 1, pp := some p, rp := arr p, ob := false, dep := none }, .leave p)
  else (idle s, .stay)

/-- The rule of a free agent in the round `≡ 0`: at the start the agent of smallest label
settles on the root; the scanning group launches its probes (the agent of rank `r` probes the
port `base + r - e`, where `e` agents stay on the head). -/
noncomputable def free0 (deg : ℕ) (arr : ℕ → ℕ) (me : Ag) (O : Multiset Ag) :
    St × AgentAct ℕ :=
  if me.2.mode = 0 then
    if rk me (me ::ₘ O) = 0 then (mkSet 1 none none false, .stay)
    else probe deg arr me.2 (rk me (me ::ₘ O) - 1)
  else if me.2.mode = 1 then
    if rk me (me ::ₘ O) < eOf (sOf O) then (idle me.2, .stay)
    else probe deg arr me.2 (me.2.base + (rk me (me ::ₘ O) - eOf (sOf O)))
  else ({ tick me.2 with dep := none }, .stay)

/-- The rule of a free agent in the round `≡ 1`: a prober looks for a settled agent. -/
noncomputable def free1 (s : St) (O : Multiset Ag) : St × AgentAct ℕ :=
  if s.pp.isSome = true then ({ tick s with ob := decide (∃ a ∈ O, a.2.set = true) }, .stay)
  else (tick s, .stay)

/-- The rule of a free agent in the round `≡ 2`: a prober looks again and comes back; an agent
on the head reads the parent port of an empty head off its coverer. -/
noncomputable def free2 (s : St) (O : Multiset Ag) : St × AgentAct ℕ :=
  if s.pp.isSome = true then
    ({ tick s with ob := s.ob || decide (∃ a ∈ O, a.2.set = true) }, .leave s.rp)
  else ({ tick s with pH := (vOf O).bind St.pu }, .stay)

/-- The parent port of the head: its settler's, or the one read off the coverer. -/
def parOf (s0 : Option St) (pH : Option ℕ) : Option ℕ :=
  match s0 with
  | some t => t.par
  | none => pH

/-- The new node is left empty: the head's settler covers nothing yet. -/
def firstOf (s0 : Option St) : Bool := (s0.map (fun t => t.cov.isNone)).getD false

/-- The pointer the tour follows at the head. -/
def effOf (mode : ℕ) (s0 : Option St) (ptr : Option ℕ) : Option ℕ :=
  if mode = 2 then (match s0 with | some t => t.lc | none => ptr) else ptr

/-- **The rule of a free agent in the round `≡ 3`**: the decision of the group. -/
noncomputable def free3 (deg : ℕ) (arr : ℕ → ℕ) (me : Ag) (O : Multiset Ag) :
    St × AgentAct ℕ :=
  let s := me.2
  let all := me ::ₘ O
  let s0 := sOf O
  let F := Fc all
  let s2 : St := { tick s with pp := none, ob := false, pH := none, rp := 0 }
  if s.mode = 1 then
    match minU all with
    | some q =>
      if firstOf s0 = false ∧ rk me all = 0 then (mkSet 0 (some (arr q)) s.lcH false, .leave q)
      else ({ s2 with
          mode := (if F = s.cnt + 1 then 2 else 1), base := 0, lcH := none, ptr := none,
          cnt := (if firstOf s0 = true then s.cnt + 1 else s.cnt) }, .leave q)
    | none =>
      if deg ≤ s.base + (F - eOf s0) then
        match parOf s0 (gpH all) with
        | some b => ({ s2 with
            mode := 1, base := arr b + 1, lcH := some (arr b),
            dep := (if s0.isSome = true then none else some s.lcH) }, .leave b)
        | none => (s2, .stay)
      else ({ s2 with base := s.base + (F - eOf s0) }, .stay)
  else if s.mode = 2 ∨ s.mode = 3 then
    match effOf s.mode s0 s.ptr with
    | some q => ({ s2 with
        mode := 2,
        ptr := (match s0 with
          | some t => if t.cov = some q then t.lcu else none
          | none => none) }, .leave q)
    | none =>
      if s0.isNone = true ∧ rk me all = 0 then (mkSet 0 none none true, .stay)
      else match parOf s0 (gpH all) with
        | some b => ({ s2 with
            mode := 3,
            ptr := (match s0 with
              | some t => t.ps
              | none => none) }, .leave b)
        | none => (s2, .stay)
  else (s2, .stay)

/-- **The rule**: the new record and the action (a port as a number), from the degree of the
node, its arrival ports, the agent and the co-located agents. -/
noncomputable def rule (deg : ℕ) (arr : ℕ → ℕ) (me : Ag) (O : Multiset Ag) :
    St × AgentAct ℕ :=
  if me.2.set = true then setRule arr me.2 O
  else match me.2.clk with
    | 0 => free0 deg arr me O
    | 1 => free1 me.2 O
    | 2 => free2 me.2 O
    | _ => free3 deg arr me O

/-! ## The program -/

/-- An action on a port given as a number. -/
def toAct (D : ℕ) : AgentAct ℕ → AgentAct (Fin D)
  | .stay => .stay
  | .leave p => if h : p < D then .leave ⟨p, h⟩ else .stay
  | .terminate => .terminate

/-- The arrival port of the port `p`, as a number. -/
def arrN (D : ℕ) (arr : Fin D → Fin D) (p : ℕ) : ℕ :=
  if h : p < D then (arr ⟨p, h⟩).val else 0

/-- The key of an agent: its label. -/
def key {D : ℕ} (m : GraphAgentMem 1 D ℕ) : ℕ := m.label.getD 0

/-- The default output (dispersion reads no output). -/
def noOutput : AgentOutput := ⟨none, none, none, none⟩

/-- **The covering DFS**: one internal state, one value of carried data, and the register
holding the record. -/
noncomputable def coverProgram : GraphUniformProgram where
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
  output := fun _ => ⟨fun _ _ => noOutput⟩

/-- The program reads the co-located agents; it is admissible for every communication model
other than `none`. This unfolds the definitionally equal legacy admissibility guard. -/
theorem coverProgram_admissible (axes : GraphAgentAxes) (h : axes.communication ≠ .none) :
    (axes.communication = .none → coverProgram.Silent) := fun hc => absurd hc h

end MobilityMatters.Survey.Dispersion.CoverDFS
