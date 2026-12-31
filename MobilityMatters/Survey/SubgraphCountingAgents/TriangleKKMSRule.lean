module

public import MobilityMatters.Survey.SubgraphCountingAgents.TrianglePhases
public import MobilityMatters.Techniques.GraphDFS.IDDFS

@[expose] public section

/-!
# P0: a token-head rule for dispersion with a stored spanning tree (hub task #6919, for #2399)

**An own variant**, not a transcription of [Kshemkalyani2025NearLinear] Algorithms 1 to 7: the head of
a group is a **token** held by a settled agent, so no home stays empty and no singleton election is
needed.  Kept from [Sudo2024NearLinear]: probing by helpers, levels, weak and strong zombies.

An agent is a start agent (`role = 0`), a zombie (`1`, no home yet), a settler (`2`) or frozen (`3`).
A group is a pair (level, label), compared lexicographically; the group of a node never decreases.
One **unit** has nine rounds (`clk % 9`):

| slot | action | Lean name |
|---|---|---|
| 0 | settle a zombie at an empty node; the strongest token wins; level-up; end of a pass | `slot0` |
| 1-4 | probe: helpers arrive; ports are assigned; explorers read neighbours; report and return | `slot1` .. `slot4` |
| 5 | the token moves: zombies carry it, a lone settler takes it when its schedule bit `goes` allows | `slot5` |
| 6 | a visiting settler hands the token over; everybody returns home | `slot6` |
| 7-8 | zombies without a token follow the pointers (weak ones twice, strong ones once) | `slot78` |

Passes of the token: 1 = depth-first search, 2 = walk of the finished tree, 3 = the same walk, which
freezes every node on the way up.  The root raises `dn` at the end of pass 3.  Two rules are new
against [Sudo2024NearLinear]: a lone token that dies leaves a `grave` (its level), and a token that
captures a live head of its own level goes one level up.

Port codes: `0` = none, `q + 1` = port `q`.  The start register `0` decodes to the all-zero record.

| source | Lean name | status |
|---|---|---|
| own variant of [Kshemkalyani2025NearLinear] Alg. 1-7, [Sudo2024NearLinear] | `core`, `tkRule` | DEFINED |
| the stored tree and the flag of `TreeDoneCert` | `parOf`, `kidsOf`, `doneOf` | DEFINED |
| the register code | `enc`, `dec`, `dec_enc`, `dec_zero` | PROVED |
| size of the code of one record | `size_enc_le` | PROVED |
| every field stays small along a run; register size at round `t` | `run_good` | PROVED |
| `Bounded`, once all agents are frozen by a round `s ≤ C₀ n log² n + C₀` | `bounded_of_frozen` | PROVED (CONDITIONAL: such an `s` exists) |
| a frozen agent is a fixed point | `rule_frozen` | PROVED |
| dispersion, tree, unique flag, `O(n log² n)` time (`TreeDoneCert`) | - | NOT STATED here (task #2399) |
-/

namespace MobilityMatters.Survey.SubgraphCountingAgents.TriangleKKMSRule

open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleSpec
open MobilityMatters.Survey.SubgraphCountingAgents.TrianglePhases
open MobilityMatters.Survey.Dispersion.CoverDFS (be bd bd_be size_pair_le)
open MobilityMatters.Survey.Dispersion.IDDFS (stkEnc stkDec stkDec_stkEnc stkEnc_lt)

/-! ## The record -/

/-- **The record of an agent.**  `entry` the port it came in by; `lvl` a zombie's level; `tk tl tb tf
tp` the carried token (present, level, label, forward, pass); `gl gb` the group; `par kids` the tree;
`head pass cur` the held token, its pass and the next child; `nxt` the pointer; `chk pdone` the probe;
`hlp hport` the port to a probing head and the port home; `xp xl xb found` an exploration; `outp` the
port of a lone token; `grave` the level of a token that died; `frz` freeze soon; `dn` the flag. -/
structure St where
  role : ℕ := 0
  clk : ℕ := 0
  entry : ℕ := 0
  lvl : ℕ := 0
  tk : Bool := false
  tl : ℕ := 0
  tb : ℕ := 0
  tf : Bool := false
  tp : ℕ := 0
  away : Bool := false
  gl : ℕ := 0
  gb : ℕ := 0
  par : ℕ := 0
  kids : ℕ := 0
  head : Bool := false
  pass : ℕ := 0
  hlp : ℕ := 0
  cur : ℕ := 0
  grave : ℕ := 0
  nxt : ℕ := 0
  chk : ℕ := 0
  pdone : Bool := false
  hport : ℕ := 0
  xp : ℕ := 0
  xl : ℕ := 0
  xb : ℕ := 0
  found : Bool := false
  outp : ℕ := 0
  frz : Bool := false
  dn : Bool := false

/-- The numbers of a record, without the bitmask `kids`. -/
def toL (s : St) : List ℕ :=
  [s.role, s.clk, s.entry, s.lvl, be s.tk, s.tl, s.tb, be s.tf, s.tp, be s.away, s.gl, s.gb, s.par,
    be s.head, s.pass, s.hlp, s.cur, s.grave, s.nxt, s.chk, be s.pdone, s.hport, s.xp, s.xl, s.xb,
    be s.found, s.outp, be s.frz, be s.dn]

/-- The record of a list of numbers and a bitmask. -/
def ofL (l : List ℕ) (kids : ℕ) : St where
  role := l.getD 0 0
  clk := l.getD 1 0
  entry := l.getD 2 0
  lvl := l.getD 3 0
  tk := bd (l.getD 4 0)
  tl := l.getD 5 0
  tb := l.getD 6 0
  tf := bd (l.getD 7 0)
  tp := l.getD 8 0
  away := bd (l.getD 9 0)
  gl := l.getD 10 0
  gb := l.getD 11 0
  par := l.getD 12 0
  kids := kids
  head := bd (l.getD 13 0)
  pass := l.getD 14 0
  hlp := l.getD 15 0
  cur := l.getD 16 0
  grave := l.getD 17 0
  nxt := l.getD 18 0
  chk := l.getD 19 0
  pdone := bd (l.getD 20 0)
  hport := l.getD 21 0
  xp := l.getD 22 0
  xl := l.getD 23 0
  xb := l.getD 24 0
  found := bd (l.getD 25 0)
  outp := l.getD 26 0
  frz := bd (l.getD 27 0)
  dn := bd (l.getD 28 0)

/-- The largest number of a record. -/
def top (s : St) : ℕ := (toL s).foldr max 0

/-- **The register code of a record**: the largest number `M`, the list of the numbers in base
`M + 2`, and the bitmask of the child ports. -/
def enc (s : St) : ℕ := Nat.pair (Nat.pair (top s) (stkEnc (top s) (toL s))) s.kids

/-- The record a register stands for. -/
def dec (x : ℕ) : St :=
  ofL (stkDec (Nat.unpair (Nat.unpair x).1).1 (Nat.unpair (Nat.unpair x).1).2) (Nat.unpair x).2

/-- Every entry of a list is at most the largest one. -/
theorem le_foldr_max : ∀ (l : List ℕ), ∀ p ∈ l, p ≤ l.foldr max 0
  | [], p, hp => by simp at hp
  | a :: l, p, hp => by
    have ih := le_foldr_max l
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hp with h | h
    · subst h; exact le_max_left _ _
    · exact (ih p h).trans (le_max_right _ _)

/-- The largest entry is at most any bound of the entries. -/
theorem foldr_max_le : ∀ (l : List ℕ) (M : ℕ), (∀ p ∈ l, p ≤ M) → l.foldr max 0 ≤ M
  | [], _, _ => by simp
  | a :: l, M, h => by
    have ih := foldr_max_le l M (fun q hq => h q (List.mem_cons_of_mem _ hq))
    simp only [List.foldr_cons]
    exact max_le (h a List.mem_cons_self) ih

/-- Reading the numbers of a record gives the record back. -/
theorem ofL_toL (s : St) : ofL (toL s) s.kids = s := by
  have h : ∀ b : Bool, bd (be b) = b := bd_be
  cases s
  simp [ofL, toL, h]

/-- **Decoding inverts the code.** -/
theorem dec_enc (s : St) : dec (enc s) = s := by
  simp only [dec, enc, Nat.unpair_pair]
  rw [stkDec_stkEnc (top s) (toL s) (le_foldr_max (toL s))]
  exact ofL_toL s

/-- **The start register `0` decodes to the all-zero record.** -/
theorem dec_zero : dec 0 = {} := by
  have h1 : Nat.unpair 0 = (0, 0) := Nat.unpair_zero
  have h2 : stkDec 0 0 = [] := stkDec_stkEnc 0 [] (by simp)
  simp [dec, h1, h2, ofL, bd]

/-! ## Helpers -/

/-- An agent as its node mates read it: label and record. -/
abbrev Ag : Type := ℕ × St

/-- Lexicographic comparison of two pairs (level, label). -/
def glt (a b c d : ℕ) : Bool := decide (a < c ∨ (a = c ∧ b < d))

/-- **The schedule bit** of the label `x` in the unit `U`: the bits of the label, then their
complements, with period `2 (2 size U + 4)`. -/
def goes (x U : ℕ) : Bool :=
  x.testBit (U % (2 * (2 * U.size + 4)) % (2 * U.size + 4)) !=
    decide (2 * U.size + 4 ≤ U % (2 * (2 * U.size + 4)))

/-- A best element of a list for the strict comparison `r`. -/
def pick (r : Ag → Ag → Bool) : List Ag → Option Ag
  | [] => none
  | a :: l =>
    match pick r l with
    | none => some a
    | some b => some (if r b a then b else a)

/-- The code of the first child port `x < deg` with `q ≤ x`, or `0`. -/
def nextKid (deg kids q : ℕ) : ℕ :=
  match (List.range deg).find? fun x => decide (q ≤ x) && kids.testBit x with
  | some x => x + 1
  | none => 0

/-- The bitmask of a port code. -/
def pbit (p : ℕ) : ℕ := if p = 0 then 0 else 2 ^ (p - 1)

/-- One more round. -/
def tick (m : St) : St := { m with clk := m.clk + 1 }

/-- The node of `m` joins the group `(l, b)`, with the token and the parent port `p`. -/
def capture (m : St) (l b p : ℕ) : St :=
  { m with gl := l, gb := b, par := p, kids := 0, head := true, pass := 1, hlp := 0, cur := 0,
           grave := 0, nxt := 0, chk := 0, pdone := false }

/-- The settler `m` gets the token `(l, b)` (forward `fw`, pass `ps`) through its port `pin`. -/
def receive (deg : ℕ) (m : St) (l b : ℕ) (fw : Bool) (ps pin : ℕ) : St :=
  if glt m.gl m.gb l b = true then
    if m.head = true ∧ m.gl = l then capture m (l + 1) b 0 else capture m l b pin
  else if m.gl = l ∧ m.gb = b then
    if ps = 1 then
      { m with head := true, pass := ps, kids := m.kids ||| pbit pin, nxt := 0, chk := 0,
               pdone := false }
    else { m with head := true, pass := ps, cur := nextKid deg m.kids (if fw then 0 else pin) }
  else m

/-- The next forward port of the token at `m`: the new node of pass 1, or the next child. -/
def tport (m : St) : ℕ := if m.pass = 1 then m.nxt else m.cur

/-- The next move of the token at `m`: `none` not ready, `(0, _)` the pass ends here, else the port
code and whether the move is forward. -/
def tgt (m : St) : Option (ℕ × Bool) :=
  if m.pass = 1 ∧ m.pdone = false then none
  else if tport m ≠ 0 then some (tport m, true)
  else some (m.par, false)

/-- A settler. -/
def isS (a : Ag) : Bool := a.2.role == 2
/-- A settler at its home. -/
def home (a : Ag) : Bool := isS a && !a.2.away
/-- A settler away from its home. -/
def awayS (a : Ag) : Bool := isS a && a.2.away
/-- A zombie or a start agent. -/
def isZ (a : Ag) : Bool := decide (a.2.role ≤ 1)
/-- Two agents of one group. -/
def same (a s : Ag) : Bool := a.2.gl == s.2.gl && a.2.gb == s.2.gb
/-- The settler of the node, when it is at home. -/
def psi (al : List Ag) : Option Ag := al.find? home
/-- Comparison of the carried tokens. -/
def tokGt (a b : Ag) : Bool := glt b.2.tl b.2.tb a.2.tl a.2.tb
/-- Comparison of the labels. -/
def labLt (a b : Ag) : Bool := decide (a.1 < b.1)
/-- The token at `m` still probes. -/
def probing (m : St) : Bool := m.head && m.pass == 1 && !m.pdone

/-! ## Slot 0: resolve -/

/-- The level of an agent without a home (a start agent has level 1). -/
def el (a : Ag) : ℕ := if a.2.role = 0 then 1 else a.2.lvl

/-- The carrier of the strongest arriving token. -/
def best0 (al : List Ag) : Option Ag := pick tokGt (al.filter fun a => isZ a && a.2.tk)

/-- The token of `b` is not weaker than the group of the node. -/
def alive0 (al : List Ag) (b : Ag) : Bool :=
  match psi al with
  | none => true
  | some s => !glt b.2.tl b.2.tb s.2.gl s.2.gb

/-- `a` carries the token that survives. -/
def winner0 (al : List Ag) (a : Ag) : Bool :=
  match best0 al with
  | none => false
  | some b => alive0 al b && a.1 == b.1

/-- The level of `a` after the comparison: the carrier of a dead token takes its level. -/
def lev0 (al : List Ag) (a : Ag) : ℕ :=
  if a.2.tk = true ∧ winner0 al a = false then max (el a) a.2.tl else el a

/-- The record of a new settler: a fresh group of level 1, or the group of the arriving token. -/
def fresh0 (b : Option Ag) (x : ℕ) : St :=
  match b with
  | none => capture {} 1 x 0
  | some b => capture {} b.2.tl b.2.tb b.2.entry

/-- The settler of the node after settling and after the arrival of the strongest token. -/
def owner0 (deg : ℕ) (al : List Ag) : Option Ag :=
  match psi al with
  | some s =>
    match best0 al with
    | none => some s
    | some b => some (s.1, receive deg s.2 b.2.tl b.2.tb b.2.tf b.2.tp b.2.entry)
  | none =>
    match pick (fun x y => glt (lev0 al x) x.1 (lev0 al y) y.1) (al.filter isZ) with
    | none => none
    | some z => some (z.1, fresh0 (best0 al) z.1)

/-- A zombie of the level of the token at `p`: it makes the token go one level up. -/
def mate0 (al : List Ag) (p : Ag) : Option Ag :=
  if p.2.head = true then
    pick labLt (al.filter fun a => isZ a && a.1 != p.1 && lev0 al a == p.2.gl)
  else none

/-- The end of a pass at the root: the next pass, or the flag. -/
def endpass (deg : ℕ) (m : St) : St :=
  if m.head = true ∧ (tgt m).map Prod.fst = some 0 then
    if m.pass < 3 then { m with pass := m.pass + 1, cur := nextKid deg m.kids 0 }
    else { m with dn := true }
  else m

/-- The level-up of slot 0. -/
def levelup (z : Option Ag) (m : St) : St :=
  match z with
  | none => m
  | some _ => capture m (m.gl + 1) m.gb 0

/-- **Slot 0.** -/
def slot0 (deg : ℕ) (me : Ag) (al : List Ag) : St :=
  match owner0 deg al with
  | none => tick me.2
  | some p =>
    if me.1 = p.1 then
      if (endpass deg (levelup (mate0 al p) p.2)).dn = true then
        { endpass deg (levelup (mate0 al p) p.2) with
          role := 3, clk := 0, entry := 0, nxt := 0, cur := 0, head := false }
      else
        { endpass deg (levelup (mate0 al p) p.2) with
          role := 2, clk := me.2.clk + 1, away := false, tk := false }
    else if isZ me = true then
      { tick me.2 with
        role := 1, tk := false
        lvl := if (mate0 al p).map Prod.fst = some me.1 then 0 else lev0 al me }
    else tick me.2

/-! ## Slots 1 to 4: the probe -/

/-- The code of the first of the `chk` checked ports without a helper, or `0`. -/
def firstMiss (chk : ℕ) (e : List ℕ) : ℕ :=
  match (List.range chk).find? fun x => !(e.contains (x + 1)) with
  | some x => x + 1
  | none => 0

/-- The checked port of the head `s` whose settler did not come to help, or `0`. -/
def miss (al : List Ag) (s : Ag) : ℕ :=
  firstMiss s.2.chk ((al.filter fun a => awayS a && same a s).map fun a => a.2.entry)

/-- The rank of `me` in the probing team: the helpers, the zombies and the head. -/
def rank (al : List Ag) (s me : Ag) : ℕ :=
  (al.filter fun a => (isZ a || a.1 == s.1 || (awayS a && same a s)) && labLt a me).length

/-- **Slot 1**: the helpers go to the head. -/
def slot1 (me : Ag) : St × ℕ :=
  if isS me = true ∧ me.2.hlp ≠ 0 then ({ tick me.2 with away := true }, me.2.hlp)
  else (tick me.2, 0)

/-- The record at the start of slot 2: a helper stores its port home. -/
def prep2 (me : Ag) : St :=
  if awayS me = true then { tick me.2 with xp := 0, hport := me.2.entry }
  else { tick me.2 with xp := 0 }

/-- A helper that is not needed any more goes home; everybody else stays. -/
def leave2 (me : Ag) (m : St) : St × ℕ :=
  if awayS me = true then ({ m with hlp := 0, away := false }, m.hport) else (m, 0)

/-- **Slot 2**: the end of the probe, or a port for every member of the team. -/
def slot2 (deg : ℕ) (me : Ag) (al : List Ag) : St × ℕ :=
  match psi al with
  | none => leave2 me (prep2 me)
  | some s =>
    if (probing s.2 && (isZ me || same me s)) = false then leave2 me (prep2 me)
    else if miss al s ≠ 0 ∨ s.2.chk = deg then
      if home me = true then ({ prep2 me with pdone := true, nxt := miss al s }, 0)
      else leave2 me (prep2 me)
    else if s.2.chk + 1 + rank al s me ≤ deg then
      ({ prep2 me with
          xp := s.2.chk + 1 + rank al s me, xl := s.2.gl, xb := s.2.gb, found := false
          away := (prep2 me).away || isS me }, s.2.chk + 1 + rank al s me)
    else (prep2 me, 0)

/-- **Slot 3**: an explorer reads the group of the neighbour and goes back; the neighbour, when it
is in the same group, becomes a helper. -/
def slot3 (me : Ag) (al : List Ag) : St × ℕ :=
  if me.2.xp ≠ 0 then
    ({ tick me.2 with
        found := (psi al).any fun s => s.2.gl == me.2.xl && s.2.gb == me.2.xb }, me.2.entry)
  else if home me = true then
    match al.find? fun a => a.2.xp != 0 && (a.2.xl == me.2.gl && a.2.xb == me.2.gb) with
    | some a => ({ tick me.2 with hlp := a.2.entry }, 0)
    | none => (tick me.2, 0)
  else (tick me.2, 0)

/-- **Slot 4**: the head counts the reports; the helpers go home. -/
def slot4 (deg : ℕ) (me : Ag) (al : List Ag) : St × ℕ :=
  if isS me = true ∧ probing me.2 = true then
    match pick (fun x y => decide (x.2.xp < y.2.xp))
        (al.filter fun a => a.2.xp != 0 && !a.2.found) with
    | none =>
      ({ tick me.2 with
          xp := 0, away := false
          chk := min deg (me.2.chk + (al.filter fun a => a.2.xp != 0).length) }, 0)
    | some b =>
      ({ tick me.2 with
          xp := 0, away := false, nxt := b.2.xp, pdone := true
          chk := min deg (me.2.chk + (al.filter fun a => a.2.xp != 0).length) }, 0)
  else if awayS me = true then ({ tick me.2 with xp := 0, away := false }, me.2.hport)
  else ({ tick me.2 with xp := 0 }, 0)

/-! ## Slots 5 and 6: the token moves -/

/-- `m` takes the token of the settler `s`. -/
def take (m s : St) (fw : Bool) : St :=
  { m with tk := true, tl := s.gl, tb := s.gb, tf := fw, tp := s.pass }

/-- The move of the token of `s` through the port `t.1 ≠ 0`. -/
def send (me : Ag) (al : List Ag) (s : St) (t : ℕ × Bool) : St × ℕ :=
  match pick labLt (al.filter isZ) with
  | some z =>
    if home me = true then ({ tick me.2 with head := false, nxt := t.1 }, 0)
    else if isZ me = true then
      (if me.1 = z.1 then take (tick me.2) s t.2 else tick me.2, t.1)
    else (tick me.2, 0)
  | none =>
    if home me = true ∧ goes me.1 (me.2.clk / 9) = true then
      ({ take (tick me.2) s t.2 with away := true, outp := t.1 }, t.1)
    else (tick me.2, 0)

/-- The next move of the token that the node holds, if there is one. -/
def tokenMove (al : List Ag) : Option (Ag × (ℕ × Bool)) :=
  match psi al with
  | none => none
  | some s =>
    if s.2.head = true then
      match tgt s.2 with
      | none => none
      | some t => if t.1 = 0 then none else some (s, t)
    else none

/-- **Slot 5**: the zombies carry the token; without zombies the settler goes itself. -/
def slot5 (me : Ag) (al : List Ag) : St × ℕ :=
  match tokenMove al with
  | none => (tick me.2, 0)
  | some x => send me al x.1.2 x.2

/-- The visiting settler with the strongest token. -/
def best6 (al : List Ag) : Option Ag := pick tokGt (al.filter fun a => awayS a && a.2.tk)

/-- No token survives at the visited settler `s`. -/
def dies6 (al : List Ag) (s : Ag) : Bool :=
  !s.2.head && (best6 al).any fun b => glt b.2.tl b.2.tb s.2.gl s.2.gb

/-- **Slot 6**: a visiting settler hands its token over and goes home. -/
def slot6 (deg : ℕ) (me : Ag) (al : List Ag) : St × ℕ :=
  if awayS me = true then
    match psi al with
    | none => ({ tick me.2 with tk := false }, me.2.entry)
    | some s =>
      ({ tick me.2 with
          tk := false, head := false, nxt := me.2.outp
          grave := if dies6 al s = true then me.2.gl else me.2.grave
          frz := me.2.frz || (me.2.tp == 3 && !me.2.tf) }, me.2.entry)
  else if home me = true then
    match best6 al with
    | none => (tick me.2, 0)
    | some b => (receive deg (tick me.2) b.2.tl b.2.tb b.2.tf b.2.tp b.2.entry, 0)
  else (tick me.2, 0)

/-! ## Slots 7 and 8: zombies without a token -/

/-- The level of the zombie `me`: the smallest zombie at a grave takes its level. -/
def lvl78 (me : Ag) (al : List Ag) (s : Ag) : ℕ :=
  if (pick labLt (al.filter isZ)).map Prod.fst = some me.1 then max me.2.lvl s.2.grave
  else me.2.lvl

/-- The zombies at the settler `s` are weak. -/
def weak78 (al : List Ag) (s : Ag) : Bool :=
  decide (s.2.grave < s.2.gl) && (al.filter isZ).all fun a => decide (a.2.lvl < s.2.gl)

/-- A settler in slots 7 and 8: back home, the grave is taken, pass 3 freezes the node. -/
def settle78 (me : Ag) (al : List Ag) : St :=
  if me.2.frz = true then
    { tick me.2 with
      away := false, role := 3, clk := 0, entry := 0, nxt := 0, cur := 0, frz := false
      grave := if me.2.head = false ∧ al.any isZ = true then 0 else me.2.grave }
  else
    { tick me.2 with
      away := false
      grave := if me.2.head = false ∧ al.any isZ = true then 0 else me.2.grave }

/-- **Slots 7 and 8**: weak zombies follow the pointers in both slots, strong ones in slot 8. -/
def slot78 (me : Ag) (al : List Ag) : St × ℕ :=
  if isS me = true then (settle78 me al, 0)
  else
    match psi al with
    | none => (tick me.2, 0)
    | some s =>
      if s.2.head = true ∨ (al.filter isZ).any (fun a => a.2.tk) = true then (tick me.2, 0)
      else ({ tick me.2 with lvl := lvl78 me al s },
        if me.2.clk % 9 = 8 ∨ weak78 al s = true then s.2.nxt else 0)

/-! ## The rule -/

/-- **One round of the rule** on records: the new record and the port code of the move. -/
def core (deg : ℕ) (me : Ag) (al : List Ag) : St × ℕ :=
  if me.2.clk % 9 = 0 then (slot0 deg me al, 0)
  else if me.2.clk % 9 = 1 then slot1 me
  else if me.2.clk % 9 = 2 then slot2 deg me al
  else if me.2.clk % 9 = 3 then slot3 me al
  else if me.2.clk % 9 = 4 then slot4 deg me al
  else if me.2.clk % 9 = 5 then slot5 me al
  else if me.2.clk % 9 = 6 then slot6 deg me al
  else slot78 me al

/-- The agent a light shows. -/
def agOf {D : ℕ} (l : TMem 1 D) : Ag := (l.label.getD 0, dec l.reg)

/-- The agents at the node, the own one included, in the order of the codes of label and register. -/
def ags {D : ℕ} (l : TMem 1 D) (co : Multiset (TMem 1 D)) : List Ag :=
  (((l ::ₘ co).map fun x => Nat.pair (x.label.getD 0) x.reg).sort (· ≤ ·)).map
    fun x => ((Nat.unpair x).1, dec (Nat.unpair x).2)

/-- **The token-head rule**, as a rule of the family. -/
def tkRule : TRule 1 := fun D deg rev l co =>
  if (dec l.reg).role = 3 then (l, .stay)
  else if h : (core deg (agOf l) (ags l co)).2 ≠ 0 ∧ (core deg (agOf l) (ags l co)).2 ≤ deg ∧
      (core deg (agOf l) (ags l co)).2 - 1 < D then
    ({ l with reg := enc { (core deg (agOf l) (ags l co)).1 with
        entry := (rev ⟨(core deg (agOf l) (ags l co)).2 - 1, h.2.2⟩).val + 1 } },
      .leave ⟨(core deg (agOf l) (ags l co)).2 - 1, h.2.2⟩)
  else ({ l with reg := enc (core deg (agOf l) (ags l co)).1 }, .stay)

/-- The stored parent port. -/
def parOf (D : ℕ) (l : TMem 1 D) : Option (Fin D) :=
  if h : (dec l.reg).par ≠ 0 ∧ (dec l.reg).par - 1 < D then some ⟨(dec l.reg).par - 1, h.2⟩ else none

/-- The stored child ports. -/
def kidsOf (D : ℕ) (l : TMem 1 D) : Finset (Fin D) :=
  Finset.univ.filter fun q => (dec l.reg).kids.testBit q.val = true

/-- The flag of the leader. -/
def doneOf (D : ℕ) (l : TMem 1 D) : Bool := (dec l.reg).dn

/-- **A frozen agent is a fixed point of the rule**, in every company. -/
theorem rule_frozen {D deg : ℕ} {rev : Fin D → Fin D} {l : TMem 1 D} {co : Multiset (TMem 1 D)}
    (h : (dec l.reg).role = 3) : tkRule D deg rev l co = (l, .stay) := by
  unfold tkRule
  simp only [h, ↓reduceIte]

/-! ## The fields stay small -/

/-- **A small record**: ports at most `D`, labels at most `N`, clock at most `c`, levels at most `V`. -/
structure Ok (D N c V : ℕ) (s : St) : Prop where
  role : s.role ≤ 3
  clk : s.clk ≤ c
  entry : s.entry ≤ D
  lvl : s.lvl ≤ V
  tl : s.tl ≤ V
  tb : s.tb ≤ N
  tp : s.tp ≤ 3
  gl : s.gl ≤ V
  gb : s.gb ≤ N
  par : s.par ≤ D
  kids : s.kids < 2 ^ D
  pass : s.pass ≤ 3
  hlp : s.hlp ≤ D
  cur : s.cur ≤ D
  grave : s.grave ≤ V
  nxt : s.nxt ≤ D
  chk : s.chk ≤ D
  hport : s.hport ≤ D
  xp : s.xp ≤ D
  xl : s.xl ≤ V
  xb : s.xb ≤ N
  outp : s.outp ≤ D

/-- The size bound of a register. -/
def szB (D N c V : ℕ) : ℕ := 2 * (60 * (Nat.size (D + N + c + V + 3 + 2) + 1) + D)

/-- **The register-size lemma**: the code of a small record has `O(D + log (N + c + V))` bits. -/
theorem size_enc_le {D N c V : ℕ} {s : St} (h : Ok D N c V s) :
    Nat.size (enc s) ≤ szB D N c V := by
  have hb : ∀ b : Bool, be b ≤ D + N + c + V + 3 := by
    intro b
    cases b
    · exact Nat.zero_le _
    · show 1 ≤ _
      omega
  have hl : ∀ p ∈ toL s, p ≤ D + N + c + V + 3 := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, -, h12, h13, h14, h15, h16, h17, h18, h19,
      h20, h21, h22⟩ := h
    intro p hp
    simp only [toL, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
      hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp <;>
    first
      | (rw [hp]; exact hb _)
      | omega
  have ht : top s ≤ D + N + c + V + 3 := foldr_max_le (toL s) _ hl
  have h1 : Nat.size (Nat.pair (top s) (stkEnc (top s) (toL s))) ≤
      2 * (30 * (Nat.size (D + N + c + V + 3 + 2) + 1)) := by
    generalize D + N + c + V + 3 = M at ht ⊢
    have hM : M + 2 < 2 ^ Nat.size (M + 2) := Nat.lt_size_self _
    have a1 : Nat.size (top s) ≤ Nat.size (M + 2) := Nat.size_le_size (by omega)
    have a2 : Nat.size (stkEnc (top s) (toL s)) ≤ Nat.size (M + 2) * 29 := by
      apply Nat.size_le.mpr
      calc stkEnc (top s) (toL s) < (top s + 2) ^ (toL s).length :=
            stkEnc_lt _ _ (le_foldr_max (toL s))
        _ = (top s + 2) ^ 29 := rfl
        _ ≤ (2 ^ Nat.size (M + 2)) ^ 29 := Nat.pow_le_pow_left (by omega) _
        _ = 2 ^ (Nat.size (M + 2) * 29) := by rw [← pow_mul]
    exact size_pair_le (by omega) (by omega)
  have h2 : Nat.size s.kids ≤ D := Nat.size_le.mpr h.kids
  unfold enc szB
  exact size_pair_le (by omega) (by omega)

/-- The all-zero record is small. -/
theorem Ok.zero (D N c V : ℕ) : Ok D N c V {} := by
  constructor <;> first | exact Nat.zero_le _ | exact Nat.two_pow_pos D

/-- The bounds may grow. -/
theorem Ok.mono {D N c V c' V' : ℕ} {s : St} (h : Ok D N c V s) (hc : c ≤ c') (hV : V ≤ V') :
    Ok D N c' V' s :=
  { h with
    clk := h.clk.trans hc
    lvl := h.lvl.trans hV
    tl := h.tl.trans hV
    gl := h.gl.trans hV
    grave := h.grave.trans hV
    xl := h.xl.trans hV }

/-- One more round. -/
theorem Ok.tick {D N c V : ℕ} {s : St} (h : Ok D N c V s) : Ok D N (c + 1) (V + 3) (tick s) :=
  { h.mono (Nat.le_succ c) (Nat.le_add_right V 3) with clk := Nat.succ_le_succ h.clk }

/-- A captured node. -/
theorem Ok.capture {D N c V : ℕ} {s : St} (h : Ok D N c V s) {l b p : ℕ} (hl : l ≤ V) (hb : b ≤ N)
    (hp : p ≤ D) : Ok D N c V (capture s l b p) :=
  { h with
    gl := hl
    gb := hb
    par := hp
    kids := Nat.two_pow_pos D
    pass := (by omega : 1 ≤ 3)
    hlp := Nat.zero_le _
    cur := Nat.zero_le _
    grave := Nat.zero_le _
    nxt := Nat.zero_le _
    chk := Nat.zero_le _ }

/-- The next child port is a port. -/
theorem nextKid_le (deg kids q : ℕ) : nextKid deg kids q ≤ deg := by
  unfold nextKid
  split
  · rename_i x hx
    have := List.mem_range.mp (List.mem_of_find?_eq_some hx)
    omega
  · exact Nat.zero_le _

/-- The missing port is a checked port. -/
theorem firstMiss_le (chk : ℕ) (e : List ℕ) : firstMiss chk e ≤ chk := by
  unfold firstMiss
  split
  · rename_i x hx
    have := List.mem_range.mp (List.mem_of_find?_eq_some hx)
    omega
  · exact Nat.zero_le _

/-- The bitmask of a port. -/
theorem pbit_lt {p D : ℕ} (h : p ≤ D) : pbit p < 2 ^ D := by
  unfold pbit
  split
  · exact Nat.two_pow_pos D
  · exact Nat.pow_lt_pow_right (by omega) (by omega)

/-- The picked element is in the list. -/
theorem pick_mem {r : Ag → Ag → Bool} : ∀ {l : List Ag} {a : Ag}, pick r l = some a → a ∈ l
  | [], a, h => by simp [pick] at h
  | x :: l, a, h => by
    cases hp : pick r l with
    | none =>
      simp only [pick, hp, Option.some.injEq] at h
      rw [← h]
      exact List.mem_cons_self
    | some b =>
      have hb := pick_mem hp
      simp only [pick, hp, Option.some.injEq] at h
      by_cases hr : r b x = true
      · rw [← h]
        simp only [hr, ↓reduceIte]
        exact List.mem_cons_of_mem _ hb
      · rw [← h]
        simp [hr]

/-- The settler of the node is one of the agents. -/
theorem psi_mem {al : List Ag} {s : Ag} (h : psi al = some s) : s ∈ al :=
  List.mem_of_find?_eq_some h

/-- An element picked from a filtered list is one of the agents. -/
theorem pick_filter_mem {r : Ag → Ag → Bool} {f : Ag → Bool} {al : List Ag} {a : Ag}
    (h : pick r (al.filter f) = some a) : a ∈ al :=
  (List.mem_filter.mp (pick_mem h)).1

/-- The arrival of a token. -/
theorem Ok.receive {D N c V deg : ℕ} {s : St} (h : Ok D N c V s) (hd : deg ≤ D) {l b ps pin : ℕ}
    {fw : Bool} (hl : l ≤ V) (hb : b ≤ N) (hps : ps ≤ 3) (hpin : pin ≤ D) :
    Ok D N c (V + 1) (receive deg s l b fw ps pin) := by
  have h' : Ok D N c (V + 1) s := h.mono le_rfl (Nat.le_succ V)
  unfold TriangleKKMSRule.receive
  split
  · split
    · exact h'.capture (Nat.succ_le_succ hl) hb (Nat.zero_le _)
    · exact h'.capture (hl.trans (Nat.le_succ V)) hb hpin
  · split
    · split
      · exact { h' with
          pass := hps
          kids := Nat.or_lt_two_pow h.kids (pbit_lt hpin)
          nxt := Nat.zero_le _
          chk := Nat.zero_le _ }
      · exact { h' with
          pass := hps
          cur := (nextKid_le _ _ _).trans hd }
    · exact h'

/-- Every agent at the node is small. -/
abbrev AllOk (D N c V : ℕ) (al : List Ag) : Prop := ∀ a ∈ al, a.1 ≤ N ∧ Ok D N c V a.2

/-- The levels after the comparison of slot 0. -/
theorem lev0_le {D N c V : ℕ} {al : List Ag} {a : Ag} (h : Ok D N c V a.2) :
    lev0 al a ≤ V + 1 := by
  have h1 := h.lvl
  have h2 := h.tl
  unfold lev0 el
  split_ifs <;> omega

/-- The settler of the node after settling and token arrival is small. -/
theorem owner0_ok {D N c V deg : ℕ} {al : List Ag} (hal : AllOk D N c V al) (hd : deg ≤ D)
    {p : Ag} (h : owner0 deg al = some p) : Ok D N c (V + 1) p.2 := by
  unfold owner0 at h
  cases hs : psi al with
  | some s =>
    have hs' := (hal s (psi_mem hs)).2
    cases hb : best0 al with
    | none =>
      simp only [hs, hb, Option.some.injEq] at h
      rw [← h]
      exact hs'.mono le_rfl (Nat.le_succ V)
    | some b =>
      have hb' := (hal b (pick_filter_mem hb)).2
      simp only [hs, hb, Option.some.injEq] at h
      rw [← h]
      exact hs'.receive hd hb'.tl hb'.tb hb'.tp hb'.entry
  | none =>
    cases hz : pick (fun x y => glt (lev0 al x) x.1 (lev0 al y) y.1) (al.filter isZ) with
    | none =>
      simp [hs, hz] at h
    | some z =>
      have hz' := (hal z (pick_filter_mem hz)).1
      simp only [hs, hz, Option.some.injEq] at h
      rw [← h]
      cases hb : best0 al with
      | none => exact (Ok.zero D N c (V + 1)).capture (Nat.le_add_left 1 V) hz' (Nat.zero_le _)
      | some b =>
        have hb' := (hal b (pick_filter_mem hb)).2
        exact (Ok.zero D N c (V + 1)).capture (hb'.tl.trans (Nat.le_succ V)) hb'.tb hb'.entry

/-- The end of a pass. -/
theorem Ok.endpass {D N c V deg : ℕ} {s : St} (h : Ok D N c V s) (hd : deg ≤ D) :
    Ok D N c V (endpass deg s) := by
  unfold TriangleKKMSRule.endpass
  split
  · split
    · rename_i h3
      exact { h with pass := h3, cur := (nextKid_le _ _ _).trans hd }
    · exact { h with }
  · exact h

/-- The level-up. -/
theorem Ok.levelup {D N c V : ℕ} {s : St} (h : Ok D N c V s) (z : Option Ag) :
    Ok D N c (V + 1) (levelup z s) := by
  have h' : Ok D N c (V + 1) s := h.mono le_rfl (Nat.le_succ V)
  cases z with
  | none => exact h'
  | some _ => exact h'.capture (Nat.succ_le_succ h.gl) h.gb (Nat.zero_le _)

/-- Slot 0 keeps the record small. -/
theorem slot0_ok {D N c V deg : ℕ} {me : Ag} {al : List Ag} (hme : Ok D N c V me.2)
    (hal : AllOk D N c V al) (hd : deg ≤ D) : Ok D N (c + 1) (V + 3) (slot0 deg me al) := by
  unfold slot0
  cases ho : owner0 deg al with
  | none => exact hme.tick
  | some p =>
    have hp : Ok D N (c + 1) (V + 3) (endpass deg (levelup (mate0 al p) p.2)) :=
      (((owner0_ok hal hd ho).levelup (mate0 al p)).endpass hd).mono (Nat.le_succ c) (by omega)
    have hclk : me.2.clk + 1 ≤ c + 1 := Nat.succ_le_succ hme.clk
    dsimp only
    split
    · split
      · exact { hp with
          role := le_rfl
          clk := Nat.zero_le _
          entry := Nat.zero_le _
          nxt := Nat.zero_le _
          cur := Nat.zero_le _ }
      · exact { hp with
          role := (by omega : 2 ≤ 3)
          clk := hclk }
    · split
      · have hl : (if (mate0 al p).map Prod.fst = some me.1 then 0 else lev0 al me) ≤ V + 3 := by
          have := lev0_le (al := al) hme
          split_ifs <;> omega
        exact { hme.tick with
          role := (by omega : 1 ≤ 3)
          lvl := hl }
      · exact hme.tick

/-- Slot 1 keeps the record small. -/
theorem slot1_ok {D N c V : ℕ} {me : Ag} (hme : Ok D N c V me.2) :
    Ok D N (c + 1) (V + 3) (slot1 me).1 := by
  unfold slot1
  split
  · exact { hme.tick with }
  · exact hme.tick

/-- The start of slot 2. -/
theorem prep2_ok {D N c V : ℕ} {me : Ag} (hme : Ok D N c V me.2) :
    Ok D N (c + 1) (V + 3) (prep2 me) := by
  unfold prep2
  split
  · exact { hme.tick with xp := Nat.zero_le _, hport := hme.entry }
  · exact { hme.tick with xp := Nat.zero_le _ }

/-- A helper that goes home. -/
theorem leave2_ok {D N c V : ℕ} {me : Ag} {m : St} (hm : Ok D N c V m) :
    Ok D N c V (leave2 me m).1 := by
  unfold leave2
  split
  · exact { hm with hlp := Nat.zero_le _ }
  · exact hm

/-- Slot 2 keeps the record small. -/
theorem slot2_ok {D N c V deg : ℕ} {me : Ag} {al : List Ag} (hme : Ok D N c V me.2)
    (hal : AllOk D N c V al) (hd : deg ≤ D) : Ok D N (c + 1) (V + 3) (slot2 deg me al).1 := by
  have hm := prep2_ok hme
  unfold slot2
  cases hs : psi al with
  | none => exact leave2_ok hm
  | some s =>
    have hs' := (hal s (psi_mem hs)).2
    dsimp only
    split
    · exact leave2_ok hm
    · split
      · split
        · exact { hm with nxt := (firstMiss_le _ _).trans hs'.chk }
        · exact leave2_ok hm
      · split
        · rename_i hq
          exact { hm with
            xp := hq.trans hd
            xl := hs'.gl.trans (Nat.le_add_right V 3)
            xb := hs'.gb }
        · exact hm

/-- Slot 3 keeps the record small. -/
theorem slot3_ok {D N c V : ℕ} {me : Ag} {al : List Ag} (hme : Ok D N c V me.2)
    (hal : AllOk D N c V al) : Ok D N (c + 1) (V + 3) (slot3 me al).1 := by
  unfold slot3
  split
  · exact { hme.tick with }
  · split
    · split
      · rename_i a ha
        exact { hme.tick with hlp := (hal a (List.mem_of_find?_eq_some ha)).2.entry }
      · exact hme.tick
    · exact hme.tick

/-- Slot 4 keeps the record small. -/
theorem slot4_ok {D N c V deg : ℕ} {me : Ag} {al : List Ag} (hme : Ok D N c V me.2)
    (hal : AllOk D N c V al) (hd : deg ≤ D) : Ok D N (c + 1) (V + 3) (slot4 deg me al).1 := by
  unfold slot4
  split
  · split
    · exact { hme.tick with xp := Nat.zero_le _, chk := (Nat.min_le_left _ _).trans hd }
    · rename_i b hb
      exact { hme.tick with
        xp := Nat.zero_le _
        nxt := (hal b (pick_filter_mem hb)).2.xp
        chk := (Nat.min_le_left _ _).trans hd }
  · split
    · exact { hme.tick with xp := Nat.zero_le _ }
    · exact { hme.tick with xp := Nat.zero_le _ }

/-- The next move of the token goes through a port, and its settler is one of the agents. -/
theorem tokenMove_ok {D N c V : ℕ} {al : List Ag} (hal : AllOk D N c V al)
    {x : Ag × (ℕ × Bool)} (h : tokenMove al = some x) : Ok D N c V x.1.2 ∧ x.2.1 ≤ D := by
  unfold tokenMove at h
  cases hs : psi al with
  | none => simp [hs] at h
  | some s =>
    have hs' := (hal s (psi_mem hs)).2
    have ht : ∀ t, tgt s.2 = some t → t.1 ≤ D := by
      intro t ht
      unfold tgt at ht
      split at ht
      · simp at ht
      · split at ht
        · obtain rfl := Option.some.inj ht
          show tport s.2 ≤ D
          unfold tport
          split
          · exact hs'.nxt
          · exact hs'.cur
        · obtain rfl := Option.some.inj ht
          exact hs'.par
    cases hg : tgt s.2 with
    | none => simp [hs, hg] at h
    | some t =>
      by_cases h1 : s.2.head = true
      · by_cases h2 : t.1 = 0
        · simp [hs, hg, h1, h2] at h
        · simp only [hs, hg, h1, h2, ↓reduceIte, Option.some.injEq] at h
          rw [← h]
          exact ⟨hs', ht t hg⟩
      · simp [hs, h1] at h

/-- A carried token. -/
theorem Ok.take {D N c V c' V' : ℕ} {m s : St} (hm : Ok D N c' V' m) (hs : Ok D N c V s)
    (hV : V ≤ V') (fw : Bool) : Ok D N c' V' (take m s fw) :=
  { hm with
    tl := hs.gl.trans hV
    tb := hs.gb
    tp := hs.pass }

/-- Slot 5 keeps the record small. -/
theorem slot5_ok {D N c V : ℕ} {me : Ag} {al : List Ag} (hme : Ok D N c V me.2)
    (hal : AllOk D N c V al) : Ok D N (c + 1) (V + 3) (slot5 me al).1 := by
  unfold slot5
  cases hx : tokenMove al with
  | none => exact hme.tick
  | some x =>
    obtain ⟨hs, ht⟩ := tokenMove_ok hal hx
    have hk := hme.tick.take hs (Nat.le_add_right V 3) x.2.2
    dsimp only
    unfold send
    split
    · split
      · exact { hme.tick with nxt := ht }
      · split
        · dsimp only
          split
          · exact hk
          · exact hme.tick
        · exact hme.tick
    · split
      · exact { hk with outp := ht }
      · exact hme.tick

/-- Slot 6 keeps the record small. -/
theorem slot6_ok {D N c V deg : ℕ} {me : Ag} {al : List Ag} (hme : Ok D N c V me.2)
    (hal : AllOk D N c V al) (hd : deg ≤ D) : Ok D N (c + 1) (V + 3) (slot6 deg me al).1 := by
  unfold slot6
  split
  · split
    · exact { hme.tick with }
    · rename_i s _
      have hg : (if dies6 al s = true then me.2.gl else me.2.grave) ≤ V + 3 := by
        have h1 := hme.gl
        have h2 := hme.grave
        split_ifs <;> omega
      exact { hme.tick with nxt := hme.outp, grave := hg }
  · split
    · split
      · exact hme.tick
      · rename_i b hb
        have hb' := (hal b (pick_filter_mem hb)).2
        have h1 : Ok D N (c + 1) V (tick me.2) :=
          { hme.mono (Nat.le_succ c) le_rfl with clk := Nat.succ_le_succ hme.clk }
        exact (h1.receive hd hb'.tl hb'.tb hb'.tp hb'.entry).mono le_rfl (by omega)
    · exact hme.tick

/-- Slots 7 and 8 keep the record small. -/
theorem slot78_ok {D N c V : ℕ} {me : Ag} {al : List Ag} (hme : Ok D N c V me.2)
    (hal : AllOk D N c V al) : Ok D N (c + 1) (V + 3) (slot78 me al).1 := by
  have h2 := hme.grave
  unfold slot78
  split
  · have hg : (if me.2.head = false ∧ al.any isZ = true then 0 else me.2.grave) ≤ V + 3 := by
      split_ifs <;> omega
    dsimp only
    unfold settle78
    split
    · exact { hme.tick with
        role := le_rfl
        clk := Nat.zero_le _
        entry := Nat.zero_le _
        nxt := Nat.zero_le _
        cur := Nat.zero_le _
        grave := hg }
    · exact { hme.tick with grave := hg }
  · split
    · exact hme.tick
    · rename_i s hs
      split
      · exact hme.tick
      · have hl : lvl78 me al s ≤ V + 3 := by
          have h3 := (hal s (psi_mem hs)).2.grave
          have h4 := hme.lvl
          unfold lvl78
          split_ifs <;> omega
        exact { hme.tick with lvl := hl }

/-- **One round keeps the record small**: the clock grows by 1, the levels by at most 3. -/
theorem core_ok {D N c V deg : ℕ} {me : Ag} {al : List Ag} (hme : Ok D N c V me.2)
    (hal : AllOk D N c V al) (hd : deg ≤ D) : Ok D N (c + 1) (V + 3) (core deg me al).1 := by
  unfold core
  split
  · exact slot0_ok hme hal hd
  split
  · exact slot1_ok hme
  split
  · exact slot2_ok hme hal hd
  split
  · exact slot3_ok hme hal
  split
  · exact slot4_ok hme hal hd
  split
  · exact slot5_ok hme hal
  split
  · exact slot6_ok hme hal hd
  · exact slot78_ok hme hal

/-! ## The register along a run -/

/-- The agents an agent reads are the shown lights. -/
theorem mem_ags {D : ℕ} {l : TMem 1 D} {co : Multiset (TMem 1 D)} {a : Ag} (h : a ∈ ags l co) :
    ∃ x ∈ l ::ₘ co, a = agOf x := by
  unfold ags at h
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
  rw [Multiset.mem_sort] at hy
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
  exact ⟨x, hx, by simp [agOf]⟩

/-- A good light: a small record in a small register. -/
abbrev Good (D N c V : ℕ) (l : TMem 1 D) : Prop :=
  l.label.getD 0 ≤ N ∧ Ok D N c V (dec l.reg) ∧ Nat.size l.reg ≤ szB D N c V

/-- The size bound is monotone. -/
theorem szB_mono {D N c V c' V' : ℕ} (hc : c ≤ c') (hV : V ≤ V') : szB D N c V ≤ szB D N c' V' := by
  have := Nat.size_le_size (show D + N + c + V + 3 + 2 ≤ D + N + c' + V' + 3 + 2 by omega)
  unfold szB
  omega

/-- **One step of the rule keeps the light good.** -/
theorem rule_good {D N c V deg : ℕ} {rev : Fin D → Fin D} {l : TMem 1 D}
    {co : Multiset (TMem 1 D)} (hd : deg ≤ D) (hl : Good D N c V l)
    (hco : ∀ x ∈ co, Good D N c V x) :
    Ok D N (c + 1) (V + 3) (dec (tkRule D deg rev l co).1.reg) ∧
      Nat.size (tkRule D deg rev l co).1.reg ≤ szB D N (c + 1) (V + 3) := by
  have hal : AllOk D N c V (ags l co) := by
    intro a ha
    obtain ⟨x, hx, rfl⟩ := mem_ags ha
    rcases Multiset.mem_cons.mp hx with h | h
    · rw [h]
      exact ⟨hl.1, hl.2.1⟩
    · exact ⟨(hco x h).1, (hco x h).2.1⟩
  have hk : Ok D N (c + 1) (V + 3) (core deg (agOf l) (ags l co)).1 :=
    core_ok (me := agOf l) hl.2.1 hal hd
  have key : ∀ s : St, Ok D N (c + 1) (V + 3) s →
      Ok D N (c + 1) (V + 3) (dec (enc s)) ∧ Nat.size (enc s) ≤ szB D N (c + 1) (V + 3) := by
    intro s hs
    rw [dec_enc]
    exact ⟨hs, size_enc_le hs⟩
  unfold tkRule
  split
  · exact ⟨hl.2.1.mono (Nat.le_succ c) (Nat.le_add_right V 3),
      hl.2.2.trans (szB_mono (Nat.le_succ c) (Nat.le_add_right V 3))⟩
  · split
    · exact key _ { hk with entry := (rev _).isLt }
    · exact key _ hk

/-- **The register along a run**: in round `t` every record is small and every register has at most
`szB D (k + k²) t (3 t)`, that is `O(D + log (k + t))`, bits. -/
theorem run_good {w : GraphAgentInstance} {k : ℕ} (R : PhaseRun tkRule w k)
    (h0 : ∀ i, R.lt 0 i = phaseLight w.D 0 (some (R.lab i))) :
    ∀ t i, (R.lt t i).label = some (R.lab i) ∧ Good w.D (k + k ^ 2) t (3 * t) (R.lt t i) := by
  intro t
  induction t with
  | zero =>
    intro i
    have hlab := (R.hlabk i).le
    rw [h0 i]
    refine ⟨rfl, hlab, ?_, ?_⟩
    · show Ok _ _ _ _ (dec 0)
      rw [dec_zero]
      exact Ok.zero _ _ _ _
    · show Nat.size 0 ≤ _
      rw [Nat.size_zero]
      exact Nat.zero_le _
  | succ t ih =>
    intro i
    have hstep := rule_good (rev := w.G.rev (R.pos t i)) (co := tCoLights (R.pos t) (R.lt t) i)
      (w.G.degree_le (R.pos t i)) (ih i).2 (by
        intro x hx
        unfold tCoLights at hx
        obtain ⟨a, -, rfl⟩ := Multiset.mem_map.mp hx
        exact (ih a).2)
    have hlab := (R.hlabk i).le
    rw [show 3 * (t + 1) = 3 * t + 3 from by ring, (R.hstep t i).2]
    refine ⟨(ih i).1, ?_, hstep.1, hstep.2⟩
    show (R.lt t i).label.getD 0 ≤ _
    rw [(ih i).1]
    exact hlab

/-- A frozen agent keeps its light. -/
theorem run_frozen {w : GraphAgentInstance} {k : ℕ} (R : PhaseRun tkRule w k) {s : ℕ} {i : Fin k}
    (h : (dec (R.lt s i).reg).role = 3) : ∀ d, R.lt (s + d) i = R.lt s i := by
  intro d
  induction d with
  | zero => rfl
  | succ d ih =>
    have h' : (dec (R.lt (s + d) i).reg).role = 3 := by rw [ih]; exact h
    rw [show s + (d + 1) = s + d + 1 from rfl, (R.hstep (s + d) i).2, rule_frozen h']
    exact ih

/-- The first edge of a walk between different nodes. -/
theorem adj_of_walk {V : Type*} {G : SimpleGraph V} : ∀ {a b : V}, G.Walk a b → a ≠ b →
    ∃ c, G.Adj a c
  | _, _, .nil, h => absurd rfl h
  | _, _, .cons h _, _ => ⟨_, h⟩

/-- An instance with two nodes has a positive degree bound. -/
theorem D_pos (w : GraphAgentInstance) (hc : w.H.Connected) (hn : 2 ≤ w.n) : 1 ≤ w.D := by
  obtain ⟨p⟩ := hc.preconnected ⟨0, by omega⟩ ⟨1, by omega⟩
  obtain ⟨c, hc'⟩ := adj_of_walk p (by simp)
  obtain ⟨q, -⟩ := (w.compat _ _).mp hc'
  exact lt_of_le_of_lt (Nat.zero_le _) q.isLt

/-- The arithmetic of the size bound: polynomially many rounds cost `O(log n)` bits. -/
theorem size_poly {D n t C₀ : ℕ} (ht : t ≤ C₀ * (n * Nat.log2 n ^ 2) + C₀) :
    Nat.size (D + (n + n ^ 2) + t + 3 * t + 3 + 2) ≤ D + 3 * Nat.log2 n + C₀ + 8 := by
  set L := Nat.log2 n with hL
  have h1 : n < 2 ^ (L + 1) := Nat.lt_log2_self
  have hLp : L < 2 ^ L := Nat.lt_two_pow_self
  have hD : D < 2 ^ D := Nat.lt_two_pow_self
  have hC : C₀ < 2 ^ C₀ := Nat.lt_two_pow_self
  rw [Nat.size_le]
  have e1 : 2 ^ (L + 1) = 2 * 2 ^ L := by ring
  have e2 : 2 ^ (D + 3 * L + C₀ + 8) = 256 * (2 ^ D * (2 ^ L) ^ 3 * 2 ^ C₀) := by ring
  rw [e1] at h1
  rw [e2]
  clear e1 e2 hL
  generalize 2 ^ L = x at *
  generalize 2 ^ D = d at *
  generalize 2 ^ C₀ = y at *
  have hx : 1 ≤ x := by omega
  have hd : 1 ≤ d := by omega
  have hy : 1 ≤ y := by omega
  have hx3 : 1 ≤ x ^ 3 := Nat.one_le_pow _ _ hx
  have a1 : n * L ^ 2 ≤ 2 * x ^ 3 := by
    calc n * L ^ 2 ≤ (2 * x) * x ^ 2 := Nat.mul_le_mul h1.le (Nat.pow_le_pow_left hLp.le 2)
      _ = 2 * x ^ 3 := by ring
  have a2 : n ^ 2 ≤ 4 * x ^ 3 := by
    calc n ^ 2 ≤ (2 * x) ^ 2 := Nat.pow_le_pow_left h1.le 2
      _ = 4 * (x ^ 2 * 1) := by ring
      _ ≤ 4 * (x ^ 2 * x) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hx)
      _ = 4 * x ^ 3 := by ring
  have a3 : n ≤ 2 * x ^ 3 := by
    calc n ≤ 2 * (x * 1) := by omega
      _ ≤ 2 * (x * x ^ 2) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ hx))
      _ = 2 * x ^ 3 := by ring
  have a4 : t ≤ 3 * (x ^ 3 * y) := by
    calc t ≤ C₀ * (n * L ^ 2) + C₀ := ht
      _ ≤ y * (2 * x ^ 3) + y * x ^ 3 :=
        Nat.add_le_add (Nat.mul_le_mul hC.le a1)
          (hC.le.trans (Nat.le_mul_of_pos_right y hx3))
      _ = 3 * (x ^ 3 * y) := by ring
  have b0 : x ^ 3 * y ≤ d * x ^ 3 * y := by
    calc x ^ 3 * y = 1 * (x ^ 3 * y) := by ring
      _ ≤ d * (x ^ 3 * y) := Nat.mul_le_mul_right _ hd
      _ = d * x ^ 3 * y := by ring
  have b1 : x ^ 3 ≤ x ^ 3 * y := Nat.le_mul_of_pos_right _ hy
  have b2 : d ≤ d * x ^ 3 * y := by
    calc d ≤ d * x ^ 3 := Nat.le_mul_of_pos_right _ hx3
      _ ≤ d * x ^ 3 * y := Nat.le_mul_of_pos_right _ hy
  omega

/-- **`Bounded` follows from the time bound**: when all agents are frozen by a round
`s ≤ C₀ (n log² n) + C₀`, the registers stay within `C (D log n) + C` bits in every round. -/
theorem bounded_of_frozen (C₀ : ℕ) : ∃ C : ℕ, ∀ (w : GraphAgentInstance) (k : ℕ)
    (R : PhaseRun tkRule w k), 2 ≤ w.n →
    (∀ i, R.lt 0 i = phaseLight w.D 0 (some (R.lab i))) →
    ∀ s ≤ C₀ * (w.n * Nat.log2 w.n ^ 2) + C₀, (∀ i, (dec (R.lt s i).reg).role = 3) →
    Bounded R C := by
  refine ⟨120 * C₀ + 1080, fun w k R hn h0 s hs hf => ?_⟩
  have hD := D_pos w R.hconn hn
  have hL : 1 ≤ Nat.log2 w.n := (Nat.le_log2 (by omega)).mpr (by omega)
  have early : ∀ t ≤ s, ∀ i,
      Nat.size (R.lt t i).reg ≤ (120 * C₀ + 1080) * (w.D * Nat.log2 w.n) + (120 * C₀ + 1080) := by
    intro t ht i
    have h1 := (run_good R h0 t i).2.2.2
    have h2 := size_poly (D := w.D) (ht.trans hs)
    unfold szB at h1
    have e : k + k ^ 2 = w.n + w.n ^ 2 := by rw [R.hkn]
    rw [e] at h1
    have h3 : w.D ≤ w.D * Nat.log2 w.n := Nat.le_mul_of_pos_right _ hL
    have h4 : Nat.log2 w.n ≤ w.D * Nat.log2 w.n := Nat.le_mul_of_pos_left _ hD
    have h5 : 1080 * (w.D * Nat.log2 w.n) ≤ (120 * C₀ + 1080) * (w.D * Nat.log2 w.n) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  intro t i
  rcases Nat.le_total t s with h | h
  · exact early t h i
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [run_frozen R (hf i) d]
    exact early s le_rfl i

end MobilityMatters.Survey.SubgraphCountingAgents.TriangleKKMSRule
