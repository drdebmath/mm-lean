module

public import Mathlib.Data.Multiset.Lattice
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.WithBot
public import MobilityMatters.Survey.BfsAgents.Dispersed.GuessDefs

@[expose] public section

/-!
# bfs-agents / dispersed: the program of the election for one guess (subtask of hub task 3073)

Definitions only (sorry-free), shared by the pieces of hub task 3073 (`exists_vGuessSpec`,
[Chand2025Trees] Alg. 1-6 and the aggregation of §4.3 for a guessed length `L` and a budget `B`,
as a program `gvProg` of the visit model of GuessDefs.lean).

**The program** (GHS/Borůvka over fragment trees, [Chand2025Trees] Alg. 2-6, with Meeting with
Neighbor, Alg. 1, for the exchanges between neighbours). The start record `encGuess L B` (tag
`L > 0`) is read as the initial state `gvInit L B` (every agent a root); the program's own
records are `gvCode x` (tag `0`). An agent whose label does not fit (`≥ 2^L`) and an agent whose
flag `ok` is raised never move and keep their record. Every other agent keeps a macro clock
`clk` (`= k` in macro round `k`). The run is cut in `gvP B = size B` **phases** of
`Φ = gvPhi B` macro rounds (idle when the stages do not fit, `¬ gvFit L B`); with `T = gvT B`
and `K = gvK L B`, the offsets of a phase are:
* `S1` `[0, T)`: **fragment identity**: a root takes its label as fragment id, stamp `ph + 1`
  and depth `0`; an unstamped agent visits its parent and copies a stamped parent's id, stamp
  and depth `+ 1`. The local values of the phase are reset; an agent of degree `> K` is open.
* `S2` `[T, T + 2LK)`: **Meeting with Neighbor**, slot `p < K` of `2L` steps: visit port `p`
  when `meetMove L label s`. A visitor reads the host (the agent at home there): a different or
  missing stamped id, an unfit host, a degree `> K` or an own missing stamp make the agent
  *open*; a stamped host of another fragment gives a candidate edge of weight
  `pair (min label) (max label)`, kept when lighter (`lbest`, port `lport`).
* `S3` `[E2, E3)`: **convergecast**: in round `r` the stamped agents of depth parity `r % 2`
  visit their parent; a home agent whose children's parity is active and whose visiting stamped
  children are all `done` becomes `done` with the minimum weight `aw` (and the port `aport` of
  the child holding it, `⊤`: its own), the flag `aopen`, the capped count `cnt`, the capped
  degree sum `sdeg`, the largest degree `mdeg` and the largest label `mlab` of its subtree.
* `S4` `[E3, E4)`: **decision and broadcast**: a stamped root decides once: success (`dec 2`,
  `ok`) when `done`, not open and the caps are not reached; merge along `aw` (`dec 1`) when
  `done` and some edge leaves; else `dec 0`. Stamped agents without the decision visit their
  parent and copy a decided parent (and on success its counts, and raise `ok`).
* `S5` `[E4, E5)`: **mutual check**: the endpoint of the chosen edge visits it by
  `meetMove`; it marks `mtl` when the agent there decided to merge along the same weight.
* `S6` offset `E5`: **merge**: the agents on the path to the chosen edge point to the child
  towards it; the endpoint points across the edge, except the smaller label of a mutual pair,
  which becomes the root.

`gvOk` reads the flag, `gvInfo` the `LeaderInfo` (leader = `ok` root; `n = cnt`,
`m = sdeg / 2`, `deg = mdeg`, `len = size mlab`).

**The pieces** (each a `Prop` here, proved in its own file): `GvSched` (schedule arithmetic),
`GvRec` (record sizes), `GvFrozen` (unfit and finished agents keep their record), `GvStamp`
(stamped agents form trees towards a root of their id), `GvSuccess` (a success decision sees
the whole graph, with exact counts), `GvSafe` (agreement and `LeaderPost`, from the previous
three), `GvStep` and `GvFinal` (one GHS phase from a good forest: halving, and the last
phase), `GvLive` (all flags raised, from `GvFrozen`, `GvStep`, `GvFinal`).

| source | Lean name | status |
|---|---|---|
| schedule of the phases | `gvPhi`, `gvP`, `gvT`, `gvK`, `gvE2`-`gvE5`, `gvFit` | definitions |
| state and records | `GvState`, `gvInit`, `gvCode`, `gvDec`, `gvView` | definitions |
| records decode | `gvView_gvCode`, `gvView_encGuess` | PROVED |
| Alg. 1-6, §4.3 aggregation | `gvProg` (`gvAct`, `gvUpd`, `gvS1`-`gvS6`) | definition |
| output | `gvOk`, `gvInfo`, `gvRun`, `gvSt` | definitions |
| invariants | `GvSched`, `GvRec`, `GvFrozen`, `GvStamp`, `GvSuccess`, `GvSafe`, `GvPar`, `gvRoots`, `GvGood`, `GvStep`, `GvFinal`, `GvLive` | definitions |
-/

namespace MobilityMatters.Survey.BfsAgents.DispersedAbs

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-! ## The schedule -/

/-- The length of a phase. -/
def gvPhi (B : ℕ) : ℕ := B / (2 * (Nat.size B + 1))

/-- The number of phases. -/
def gvP (B : ℕ) : ℕ := Nat.size B

/-- The length of a tree stage. -/
def gvT (B : ℕ) : ℕ := gvPhi B / 8

/-- The number of slots of the meeting stage (the largest degree served). -/
def gvK (L B : ℕ) : ℕ := gvPhi B / (8 * L)

/-- The end of the meeting stage `S2`. -/
def gvE2 (L B : ℕ) : ℕ := gvT B + 2 * L * gvK L B

/-- The end of the convergecast `S3`. -/
def gvE3 (L B : ℕ) : ℕ := gvE2 L B + gvT B

/-- The end of the broadcast `S4`. -/
def gvE4 (L B : ℕ) : ℕ := gvE3 L B + gvT B

/-- The end of the mutual check `S5`, the offset of the merge `S6`. -/
def gvE5 (L B : ℕ) : ℕ := gvE4 L B + 2 * L

/-- The stages fit in a phase. -/
abbrev gvFit (L B : ℕ) : Prop := gvE5 L B < gvPhi B

/-! ## States and records -/

/-- The state of an agent of `gvProg`. -/
structure GvState where
  /-- the guessed length -/
  L : ℕ
  /-- the budget -/
  B : ℕ
  /-- the macro clock -/
  clk : ℕ
  /-- the parent port (`none`: a root) -/
  par : Option ℕ
  /-- the fragment id (a label) -/
  fid : ℕ
  /-- the stamp of the id: `ph + 1` when received in phase `ph` -/
  fst : ℕ
  /-- the depth in the fragment tree -/
  dep : ℕ
  /-- the lightest edge to another fragment seen by the agent -/
  lbest : WithTop ℕ
  /-- its port -/
  lport : ℕ
  /-- the agent is open: an edge leaves its fragment, or a check failed -/
  lopen : Bool
  /-- the lightest leaving edge of the subtree -/
  aw : WithTop ℕ
  /-- the port of the child holding it (`⊤`: the agent itself) -/
  aport : WithTop ℕ
  /-- some agent of the subtree is open -/
  aopen : Bool
  /-- the convergecast of the subtree is complete -/
  done : Bool
  /-- the number of agents of the subtree (capped at `B`) -/
  cnt : ℕ
  /-- the sum of the degrees of the subtree (capped at `B * B`) -/
  sdeg : ℕ
  /-- the largest degree of the subtree -/
  mdeg : ℕ
  /-- the largest label of the subtree -/
  mlab : ℕ
  /-- the decision: `0` none, `1` merge, `2` success -/
  dec : ℕ
  /-- the weight of the chosen edge -/
  dw : ℕ
  /-- the stamp of the decision -/
  dst : ℕ
  /-- the chosen edge is chosen by both fragments -/
  mtl : Bool
  /-- the flag of the election -/
  ok : Bool

/-- The state read from the start record `encGuess L B`: a root with nothing known. -/
def gvInit (L B : ℕ) : GvState :=
  { L := L, B := B, clk := 0, par := none, fid := 0, fst := 0, dep := 0, lbest := ⊤,
    lport := 0, lopen := false, aw := ⊤, aport := ⊤, aopen := false, done := false, cnt := 0,
    sdeg := 0, mdeg := 0, mlab := 0, dec := 0, dw := 0, dst := 0, mtl := false, ok := false }

/-- The code of a flag. -/
def bCode (b : Bool) : ℕ := cond b 1 0

/-- The flag of a code. -/
def bDec (x : ℕ) : Bool := x != 0

/-- The code of an element of `WithTop ℕ`. -/
def wtCode (x : WithTop ℕ) : ℕ := if x = ⊤ then 0 else WithTop.untopD 0 x + 1

/-- The element of `WithTop ℕ` of a code. -/
def wtDec (c : ℕ) : WithTop ℕ := if c = 0 then ⊤ else ((c - 1 : ℕ) : WithTop ℕ)

/-- Four numbers in one. -/
def p4 (a b c d : ℕ) : ℕ := Nat.pair (Nat.pair a b) (Nat.pair c d)

/-- The record of a state (tag `0`; the start records have tag `L > 0`). -/
def gvCode (x : GvState) : ℕ :=
  Nat.pair 0 (Nat.pair
    (Nat.pair (p4 x.L x.B x.clk (optCode x.par)) (p4 x.fid x.fst x.dep (wtCode x.lbest)))
    (Nat.pair
      (Nat.pair (p4 x.lport (bCode x.lopen) (wtCode x.aw) (wtCode x.aport))
        (p4 (bCode x.aopen) (bCode x.done) x.cnt x.sdeg))
      (Nat.pair (p4 x.mdeg x.mlab x.dec x.dw) (p4 x.dst (bCode x.mtl) (bCode x.ok) 0))))

/-- The state of a record of tag `0`. -/
def gvDec (r : ℕ) : GvState :=
  let y := r.unpair.2
  let g1 := y.unpair.1.unpair.1
  let g2 := y.unpair.1.unpair.2
  let g3 := y.unpair.2.unpair.1.unpair.1
  let g4 := y.unpair.2.unpair.1.unpair.2
  let g5 := y.unpair.2.unpair.2.unpair.1
  let g6 := y.unpair.2.unpair.2.unpair.2
  { L := g1.unpair.1.unpair.1, B := g1.unpair.1.unpair.2, clk := g1.unpair.2.unpair.1,
    par := optDec g1.unpair.2.unpair.2,
    fid := g2.unpair.1.unpair.1, fst := g2.unpair.1.unpair.2, dep := g2.unpair.2.unpair.1,
    lbest := wtDec g2.unpair.2.unpair.2,
    lport := g3.unpair.1.unpair.1, lopen := bDec g3.unpair.1.unpair.2,
    aw := wtDec g3.unpair.2.unpair.1, aport := wtDec g3.unpair.2.unpair.2,
    aopen := bDec g4.unpair.1.unpair.1, done := bDec g4.unpair.1.unpair.2,
    cnt := g4.unpair.2.unpair.1, sdeg := g4.unpair.2.unpair.2,
    mdeg := g5.unpair.1.unpair.1, mlab := g5.unpair.1.unpair.2, dec := g5.unpair.2.unpair.1,
    dw := g5.unpair.2.unpair.2,
    dst := g6.unpair.1.unpair.1, mtl := bDec g6.unpair.1.unpair.2,
    ok := bDec g6.unpair.2.unpair.1 }

/-- The state held in a record: a start record `Nat.pair L B` (`L > 0`) gives `gvInit L B`. -/
def gvView (r : ℕ) : GvState :=
  if r.unpair.1 = 0 then gvDec r else gvInit r.unpair.1 r.unpair.2

theorem bDec_bCode (b : Bool) : bDec (bCode b) = b := by cases b <;> rfl

theorem wtDec_wtCode (x : WithTop ℕ) : wtDec (wtCode x) = x := by
  induction x using WithTop.recTopCoe with
  | top => simp [wtDec, wtCode]
  | coe a => simp [wtDec, wtCode, WithTop.untopD]; rfl

/-- Records decode. -/
theorem gvView_gvCode (x : GvState) : gvView (gvCode x) = x := by
  cases x
  simp [gvView, gvCode, gvDec, p4, Nat.unpair_pair, optDec_optCode, wtDec_wtCode, bDec_bCode]

/-- The start record decodes to the initial state. -/
theorem gvView_encGuess {L : ℕ} (B : ℕ) (hL : 0 < L) : gvView (encGuess L B) = gvInit L B := by
  simp [gvView, encGuess, Nat.unpair_pair, Nat.pos_iff_ne_zero.mp hL]

/-! ## The program -/

noncomputable section

/-- The label and record of the agent at home at the meeting node (if any). -/
def gvHost (obs : Multiset (ℕ × ℕ × Option ℕ)) : Option (ℕ × ℕ) :=
  ((obs.filter fun o => o.2.2 = none).map fun o => (o.1, o.2.1)).toList.head?

/-- The label and state of a host whose label fits `L`. -/
def gvHostSt (L : ℕ) (obs : Multiset (ℕ × ℕ × Option ℕ)) : Option (ℕ × GvState) :=
  (gvHost obs).bind fun h => if h.1 < 2 ^ L then some (h.1, gvView h.2) else none

/-- The visiting children stamped `st` (fitting labels): their arrival port and state. -/
def gvKids (L st : ℕ) (obs : Multiset (ℕ × ℕ × Option ℕ)) : Multiset (WithTop ℕ × GvState) :=
  ((obs.filter fun o => o.2.2.isSome = true ∧ o.1 < 2 ^ L).map
    fun o => (o.2.2.elim ⊤ fun q => (q : WithTop ℕ), gvView o.2.1)).filter fun k => k.2.fst = st

/-- The agent is the endpoint of the edge its fragment merges along. -/
abbrev gvEnd (x : GvState) (st : ℕ) : Prop :=
  x.dst = st ∧ x.dec = 1 ∧ x.aport = ⊤ ∧ x.lbest = ((x.dw : ℕ) : WithTop ℕ)

/-- `S1`: fragment identity. -/
def gvS1 (d l : ℕ) (x : GvState) (st : ℕ) (me : Option ℕ) (obs : Multiset (ℕ × ℕ × Option ℕ)) :
    GvState :=
  let x0 := { x with
      lbest := ⊤, lopen := decide (gvK x.L x.B < d), aw := ⊤, aport := ⊤,
      aopen := false, done := false, mtl := false }
  match x.par with
  | none => { x0 with fid := l, fst := st, dep := 0 }
  | some _ =>
    if x.fst = st then x0 else
    match me, gvHostSt x.L obs with
    | some _, some h =>
      if h.2.fst = st then { x0 with fid := h.2.fid, fst := st, dep := h.2.dep + 1 } else x0
    | _, _ => x0

/-- `S2`: Meeting with Neighbor in slot `p` (port `p`). -/
def gvS2 (d l : ℕ) (x : GvState) (st p : ℕ) (me : Option ℕ)
    (obs : Multiset (ℕ × ℕ × Option ℕ)) : GvState :=
  let x1 := { x with lopen := x.lopen || decide (gvK x.L x.B < d) || decide (x.fst ≠ st) }
  match me, gvHost obs with
  | some _, some h =>
    if h.1 < 2 ^ x.L then
      if (gvView h.2).fst = st ∧ x.fst = st ∧ (gvView h.2).fid = x.fid then x1
      else if (gvView h.2).fst = st ∧ x.fst = st then
        if ((Nat.pair (min l h.1) (max l h.1) : ℕ) : WithTop ℕ) < x.lbest then
          { x1 with
      lopen := true, lbest := ((Nat.pair (min l h.1) (max l h.1) : ℕ) : WithTop ℕ),
            lport := p }
        else { x1 with lopen := true }
      else { x1 with lopen := true }
    else { x1 with lopen := true }
  | _, _ => x1

/-- `S3`: one receiving round of the convergecast, from the visiting children `kids`. -/
def gvS3 (d l : ℕ) (x : GvState) (kids : Multiset (WithTop ℕ × GvState)) : GvState :=
  if ∀ k ∈ kids, k.2.done = true then
    { x with
      done := true, aw := (kids.map fun k => k.2.aw).inf ⊓ x.lbest,
      aport := if x.lbest = (kids.map fun k => k.2.aw).inf ⊓ x.lbest then ⊤ else
        ((kids.filter fun k => k.2.aw = (kids.map fun k => k.2.aw).inf ⊓ x.lbest).map
          fun k => k.1).inf,
      aopen := x.lopen || !decide (∀ k ∈ kids, k.2.aopen = false),
      cnt := min x.B (1 + (kids.map fun k => k.2.cnt).sum),
      sdeg := min (x.B * x.B) (d + (kids.map fun k => k.2.sdeg).sum),
      mdeg := max d (kids.map fun k => k.2.mdeg).sup,
      mlab := max l (kids.map fun k => k.2.mlab).sup }
  else { x with done := false }

/-- `S4`: the decision of a root and its broadcast. -/
def gvS4 (x : GvState) (st : ℕ) (me : Option ℕ) (obs : Multiset (ℕ × ℕ × Option ℕ)) :
    GvState :=
  if x.fst = st ∧ x.dst ≠ st then
    match x.par with
    | none =>
      if x.done = true ∧ x.aopen = false ∧ x.cnt < x.B ∧ x.sdeg < x.B * x.B then
        { x with dst := st, dec := 2, ok := true }
      else if x.done = true ∧ x.aw ≠ ⊤ then { x with dst := st, dec := 1, dw := WithTop.untopD 0 x.aw }
      else { x with dst := st, dec := 0 }
    | some _ =>
      match me, gvHostSt x.L obs with
      | some _, some h =>
        if h.2.dst = st then
          (if h.2.dec = 2 then
            { x with
      dst := st, dec := 2, ok := true, cnt := h.2.cnt, sdeg := h.2.sdeg,
              mdeg := h.2.mdeg, mlab := h.2.mlab }
          else { x with dst := st, dec := h.2.dec, dw := h.2.dw })
        else x
      | _, _ => x
  else x

/-- `S5`: the mutual check across the chosen edge. -/
def gvS5 (x : GvState) (st : ℕ) (me : Option ℕ) (obs : Multiset (ℕ × ℕ × Option ℕ)) :
    GvState :=
  if gvEnd x st then
    match me, gvHostSt x.L obs with
    | some _, some h => if h.2.dst = st ∧ h.2.dec = 1 ∧ h.2.dw = x.dw then { x with mtl := true }
      else x
    | _, _ => x
  else x

/-- `S6`: the merge. -/
def gvS6 (l : ℕ) (x : GvState) (st : ℕ) : GvState :=
  if x.dst = st ∧ x.dec = 1 ∧ x.aw = ((x.dw : ℕ) : WithTop ℕ) then
    if x.aport ≠ ⊤ then { x with par := some (WithTop.untopD 0 x.aport) }
    else if x.mtl = true ∧ l = x.dw.unpair.1 then { x with par := none }
    else { x with par := some x.lport }
  else x

/-- The run is in one of its phases (the stages fit, the phase index is `< gvP B`). -/
def gvOn (x : GvState) : Bool :=
  decide (gvFit x.L x.B) && decide (x.clk / gvPhi x.B < gvP x.B)

/-- The port visited by an active agent with state `x`, home degree `d` and label `l`. -/
def gvAct (d l : ℕ) (x : GvState) : Option ℕ :=
  if l < 2 ^ x.L ∧ x.ok = false ∧ gvOn x = true then
    if x.clk % gvPhi x.B < gvT x.B then
      (if x.fst = x.clk / gvPhi x.B + 1 then none else x.par)
    else if x.clk % gvPhi x.B < gvE2 x.L x.B then
      (if (x.clk % gvPhi x.B - gvT x.B) / (2 * x.L) < d ∧
          meetMove x.L l ((x.clk % gvPhi x.B - gvT x.B) % (2 * x.L)) = true
        then some ((x.clk % gvPhi x.B - gvT x.B) / (2 * x.L)) else none)
    else if x.clk % gvPhi x.B < gvE3 x.L x.B then
      (if x.fst = x.clk / gvPhi x.B + 1 ∧ x.dep % 2 = (x.clk % gvPhi x.B - gvE2 x.L x.B) % 2
        then x.par else none)
    else if x.clk % gvPhi x.B < gvE4 x.L x.B then
      (if x.fst = x.clk / gvPhi x.B + 1 ∧ x.dst ≠ x.clk / gvPhi x.B + 1 then x.par else none)
    else if x.clk % gvPhi x.B < gvE5 x.L x.B then
      (if gvEnd x (x.clk / gvPhi x.B + 1) ∧
          meetMove x.L l (x.clk % gvPhi x.B - gvE4 x.L x.B) = true
        then some x.lport else none)
    else none
  else none

/-- The stage update of an active agent (the clock is advanced by `gvUpd`). -/
def gvStage (d l : ℕ) (x : GvState) (me : Option ℕ) (obs : Multiset (ℕ × ℕ × Option ℕ)) :
    GvState :=
  if x.clk % gvPhi x.B < gvT x.B then gvS1 d l x (x.clk / gvPhi x.B + 1) me obs
  else if x.clk % gvPhi x.B < gvE2 x.L x.B then
    gvS2 d l x (x.clk / gvPhi x.B + 1) ((x.clk % gvPhi x.B - gvT x.B) / (2 * x.L)) me obs
  else if x.clk % gvPhi x.B < gvE3 x.L x.B then
    (if me = none ∧ x.fst = x.clk / gvPhi x.B + 1 ∧
        (x.dep + 1) % 2 = (x.clk % gvPhi x.B - gvE2 x.L x.B) % 2
      then gvS3 d l x (gvKids x.L (x.clk / gvPhi x.B + 1) obs) else x)
  else if x.clk % gvPhi x.B < gvE4 x.L x.B then gvS4 x (x.clk / gvPhi x.B + 1) me obs
  else if x.clk % gvPhi x.B < gvE5 x.L x.B then gvS5 x (x.clk / gvPhi x.B + 1) me obs
  else if x.clk % gvPhi x.B = gvE5 x.L x.B then gvS6 l x (x.clk / gvPhi x.B + 1)
  else x

/-- The new record: unfit and finished agents keep theirs; the others advance the clock. -/
def gvUpd (d l s : ℕ) (me : Option ℕ) (obs : Multiset (ℕ × ℕ × Option ℕ)) : ℕ :=
  if l < 2 ^ (gvView s).L ∧ (gvView s).ok = false then
    if gvOn (gvView s) = true then
      gvCode { gvStage d l (gvView s) me obs with clk := (gvView s).clk + 1 }
    else gvCode { gvView s with clk := (gvView s).clk + 1 }
  else s

/-- **The program** ([Chand2025Trees] Alg. 1-6 and §4.3 for one guess, in the visit model). -/
def gvProg : VProg where
  act d l s := gvAct d l (gvView s)
  upd d l s me obs := gvUpd d l s me obs

end

/-- The flag of a record. -/
def gvOk (r : ℕ) : Bool := (gvView r).ok

/-- The `LeaderInfo` of a record. -/
def gvInfo (r : ℕ) : LeaderInfo :=
  { leader := (gvView r).ok && (gvView r).par.isNone, size := (gvView r).cnt,
    edges := (gvView r).sdeg / 2, deg := (gvView r).mdeg, len := Nat.size (gvView r).mlab }

/-- The macro run of `gvProg` from the guess `L` and the budget `B`. -/
noncomputable def gvRun (w : GraphAgentInstance) (L B : ℕ) : ℕ → Fin w.team → ℕ :=
  vRun gvProg w fun _ => encGuess L B

/-- The state of agent `i` in macro round `k`. -/
noncomputable def gvSt (w : GraphAgentInstance) (L B k : ℕ) (i : Fin w.team) : GvState :=
  gvView (gvRun w L B k i)

/-! ## The pieces -/

/-- **Schedule arithmetic**: under the budget of `VGuessSpec` (and `L ≤ 6 log₂ n + 18`), the
meeting stage serves every degree, the tree stages are longer than `2n + 1`, there are at least
`log₂ n + 2` phases and the stages fit in a phase. -/
def GvSched : Prop :=
  ∃ C : ℕ, ∀ n Δ L B : ℕ, 1 ≤ n → Δ ≤ n → 0 < L → L ≤ 6 * Nat.log2 n + 18 →
    C * (n * Nat.log2 n + Δ * L * Nat.log2 n) + C ≤ B →
    Δ ≤ gvK L B ∧ 2 * n + 2 ≤ gvT B ∧ Nat.log2 n + 2 ≤ gvP B ∧ gvFit L B

/-- **Records of `O(log n + L + log B)` bits** up to macro round `B / 2`. -/
def GvRec : Prop :=
  ∃ C : ℕ, ∀ w : GraphAgentInstance, Admitted w → ∀ L B : ℕ, 0 < L → ∀ k ≤ B / 2,
    ∀ i : Fin w.team, Nat.size (gvRun w L B k i) ≤ C * (Nat.log2 w.n + L + Nat.size B) + C

/-- **Frozen agents**: an agent whose label does not fit keeps the start record, and an agent
whose flag is raised keeps its record. -/
def GvFrozen : Prop :=
  ∀ (w : GraphAgentInstance) (L B : ℕ), 0 < L → ∀ (k : ℕ) (i : Fin w.team),
    (¬ w.labels i < 2 ^ L → gvRun w L B k i = encGuess L B) ∧
    (gvOk (gvRun w L B k i) = true → gvRun w L B (k + 1) i = gvRun w L B k i)

/-- **Stamped trees**: in a phase `ph`, up to the merge, an agent stamped `ph + 1` fits, and is
either a root whose id is its label (depth `0`), or its parent port leads to an agent stamped
`ph + 1` with the same id and depth one less. -/
def GvStamp : Prop :=
  ∀ w : GraphAgentInstance, Admitted w → ∀ L B : ℕ, 0 < L → gvFit L B →
    ∀ (k : ℕ) (i : Fin w.team), k / gvPhi B < gvP B → k % gvPhi B ≤ gvE5 L B →
      (gvSt w L B k i).fst = k / gvPhi B + 1 →
      w.labels i < 2 ^ L ∧
      (((gvSt w L B k i).par = none ∧ (gvSt w L B k i).fid = w.labels i ∧
          (gvSt w L B k i).dep = 0) ∨
        ∃ p : Fin w.D, ∃ j : Fin w.team, (gvSt w L B k i).par = some p.val ∧
          p.val < w.G.degree (w.start i) ∧ w.G.nbr (w.start i) p = w.start j ∧
          (gvSt w L B k j).fst = k / gvPhi B + 1 ∧
          (gvSt w L B k j).fid = (gvSt w L B k i).fid ∧
          (gvSt w L B k j).dep + 1 = (gvSt w L B k i).dep)

/-- **A success decision sees everything**: if at the start of the broadcast of phase `ph` a
stamped root (not finished) is `done`, not open, and below the caps, then every agent fits, is
stamped with the root's label as id, has depth `< T` and is not finished, and the root's counts
are exact: `n`, the sum of the degrees, the largest degree and the largest label. -/
def GvSuccess : Prop :=
  ∀ w : GraphAgentInstance, Admitted w → ∀ L B : ℕ, 0 < L → gvFit L B →
    ∀ ph < gvP B, ∀ r : Fin w.team,
      w.labels r < 2 ^ L →
      (gvSt w L B (ph * gvPhi B + gvE3 L B) r).ok = false →
      (gvSt w L B (ph * gvPhi B + gvE3 L B) r).fst = ph + 1 →
      (gvSt w L B (ph * gvPhi B + gvE3 L B) r).par = none →
      (gvSt w L B (ph * gvPhi B + gvE3 L B) r).done = true →
      (gvSt w L B (ph * gvPhi B + gvE3 L B) r).aopen = false →
      (gvSt w L B (ph * gvPhi B + gvE3 L B) r).cnt < B →
      (gvSt w L B (ph * gvPhi B + gvE3 L B) r).sdeg < B * B →
      (∀ i : Fin w.team, w.labels i < 2 ^ L ∧
        (gvSt w L B (ph * gvPhi B + gvE3 L B) i).fst = ph + 1 ∧
        (gvSt w L B (ph * gvPhi B + gvE3 L B) i).fid = w.labels r ∧
        (gvSt w L B (ph * gvPhi B + gvE3 L B) i).dep < gvT B ∧
        (gvSt w L B (ph * gvPhi B + gvE3 L B) i).ok = false) ∧
      (gvSt w L B (ph * gvPhi B + gvE3 L B) r).cnt = w.n ∧
      (gvSt w L B (ph * gvPhi B + gvE3 L B) r).sdeg = ∑ v : Fin w.n, w.G.degree v ∧
      (gvSt w L B (ph * gvPhi B + gvE3 L B) r).mdeg = maxDeg w ∧
      (gvSt w L B (ph * gvPhi B + gvE3 L B) r).mlab = Finset.univ.sup w.labels

/-- **Safety** (clauses 1-2 of `VGuessSpec` for `gvProg`): in macro round `B / 2` the flags
agree, and a raised flag certifies a `LeaderPost`. -/
def GvSafe : Prop :=
  ∀ w : GraphAgentInstance, Admitted w → ∀ L B : ℕ, 0 < L → B % 2 = 0 →
    (∀ i j, gvOk (gvRun w L B (B / 2) i) = gvOk (gvRun w L B (B / 2) j)) ∧
    ((∃ i, gvOk (gvRun w L B (B / 2) i) = true) →
      LeaderPost w fun i => gvInfo (gvRun w L B (B / 2) i))

/-- Agent `j` stands behind the parent port of agent `i` in macro round `k`. -/
def GvPar (w : GraphAgentInstance) (L B k : ℕ) (i j : Fin w.team) : Prop :=
  ∃ p : Fin w.D, (gvSt w L B k i).par = some p.val ∧ p.val < w.G.degree (w.start i) ∧
    w.G.nbr (w.start i) p = w.start j

/-- The roots in macro round `k`. -/
noncomputable def gvRoots (w : GraphAgentInstance) (L B k : ℕ) : Finset (Fin w.team) :=
  Finset.univ.filter fun i => (gvSt w L B k i).par = none

/-- **A good start of phase `ph`**: no flag raised, the guess, the budget and the clock are
read, stamps and decisions are older than the phase, and the parent ports form a forest of
depth `< n` (every agent is a root or has a parent, and some depth function decreases by one
along every parent port). -/
def GvGood (w : GraphAgentInstance) (L B ph : ℕ) : Prop :=
  (∀ i : Fin w.team, (gvSt w L B (ph * gvPhi B) i).ok = false ∧
    (gvSt w L B (ph * gvPhi B) i).L = L ∧ (gvSt w L B (ph * gvPhi B) i).B = B ∧
    (gvSt w L B (ph * gvPhi B) i).clk = ph * gvPhi B ∧
    (gvSt w L B (ph * gvPhi B) i).fst ≤ ph ∧ (gvSt w L B (ph * gvPhi B) i).dst ≤ ph ∧
    ((gvSt w L B (ph * gvPhi B) i).par = none ∨ ∃ j, GvPar w L B (ph * gvPhi B) i j)) ∧
  ∃ dp : Fin w.team → ℕ, ∀ i : Fin w.team, dp i < w.n ∧
    ∀ j, GvPar w L B (ph * gvPhi B) i j → dp i = dp j + 1

/-- **One GHS phase** ([Chand2025Trees] Alg. 2-6): when every label fits, the meeting stage
serves every degree and the tree stages are longer than `2n + 1`, a good start of an active
phase with at least two fragments gives a good start of the next phase with at most half as
many fragments. -/
def GvStep : Prop :=
  ∀ w : GraphAgentInstance, Admitted w → ∀ L B : ℕ, 0 < L → Fits w L →
    maxDeg w ≤ gvK L B → 2 * w.n + 2 ≤ gvT B → gvFit L B → ∀ ph < gvP B,
      GvGood w L B ph → 2 ≤ (gvRoots w L B (ph * gvPhi B)).card →
      GvGood w L B (ph + 1) ∧
        2 * (gvRoots w L B ((ph + 1) * gvPhi B)).card ≤ (gvRoots w L B (ph * gvPhi B)).card

/-- **The last phase**: under the same hypotheses, a good start of an active phase with a
single fragment ends with every flag raised. -/
def GvFinal : Prop :=
  ∀ w : GraphAgentInstance, Admitted w → ∀ L B : ℕ, 0 < L → Fits w L →
    maxDeg w ≤ gvK L B → 2 * w.n + 2 ≤ gvT B → gvFit L B → ∀ ph < gvP B,
      GvGood w L B ph → (gvRoots w L B (ph * gvPhi B)).card = 1 →
      ∀ i, gvOk (gvRun w L B ((ph + 1) * gvPhi B) i) = true

/-- **Liveness** (clause 3 of `VGuessSpec` for `gvProg`, with the schedule facts as
hypotheses): every flag is raised in macro round `B / 2`. -/
def GvLive : Prop :=
  ∀ w : GraphAgentInstance, Admitted w → ∀ L B : ℕ, 0 < L → Fits w L →
    maxDeg w ≤ gvK L B → 2 * w.n + 2 ≤ gvT B → Nat.log2 w.n + 2 ≤ gvP B → gvFit L B →
      ∀ i, gvOk (gvRun w L B (B / 2) i) = true

end MobilityMatters.Survey.BfsAgents.DispersedAbs
