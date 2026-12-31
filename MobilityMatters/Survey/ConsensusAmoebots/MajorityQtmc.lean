module

public import MobilityMatters.Survey.ConsensusAmoebots.ConsensusModel
public import MobilityMatters.Theorems.SilbotLesc.Defs

@[expose] public section

/-!
# Majority consensus by silent particles: algorithm QTMC fails as printed, and a repaired rule

Hub task 6819.  Source: [DiLuna2026Consensus] (`DiLuna2026Consensus.pdf`), Theorem 16 (p. 31) with
Lemmas 11 to 15 (pp. 25-31), Algorithms 3 to 5 (pp. 24-26), Algorithm 1 (p. 11), Table 1 (p. 16).
Model: `model_majority` of `ConsensusModel.lean`, unchanged.

Theorem 16: "Algorithm QTMC correctly solves the majority consensus problem quiescently terminating in
at most O(k^2 d) epochs under SILBOT and LUMI, with chirality and back-contraction, using a constant
number of colors."

| Source | Lean name | Status |
|---|---|---|
| Table 1, 23 colours (p. 16) | `Qtmc.Hue`, `Qtmc.enc` | DEFINED |
| Algorithms 3 to 5 (pp. 24-26) as printed | `Qtmc.qtmc Qtmc.printed` | DEFINED |
| The same with line 5 of Algorithm 3 read as the prose of p. 17 | `Qtmc.qtmc Qtmc.printedProse` | DEFINED |
| Theorem 16 for the algorithm as printed | `Qtmc.qtmc_printed_fails` | FALSE: its negation is PROVED, under both readings of line 5 |
| The two-hop view (pp. 4-5) in local coordinates | `Qtmc.lmap_iff` | PROVED |
| Every pending decision of a non-leader, or of a leader expanded toward a child, is the current one (P3 of the contract; Lemma 12, p. 28, assumes this) | `Qtmc.no_stale`, `Qtmc.persist`, `Qtmc.Forest.Inv.step` | PROVED for the repaired rule on abstract election trees; that the runs of `Qtmc.qtmc Qtmc.repaired` are runs on such trees is proved in `MajorityQtmcRun.lean` and `MajorityQtmcElect.lean` |
| Repaired rule, ours and not the source's | `Qtmc.qtmc Qtmc.repaired` | DEFINED here; its correctness is PROVED in `MajorityQtmcRow.lean` (`Qtmc.repaired_solves`) |
| Row `DiLuna2026Consensus_majority_0` | `Qtmc.obligation_DiLuna2026Consensus_majority_0_at_model` in `MajorityQtmcRow.lean` | PROVED by the repaired rule, not by the printed one |
| Time `O(k^2 d)` (Lemma 14, Theorem 16) | `Qtmc.repaired_time_k2d`, `Qtmc.repaired_time` in `MajorityQtmcRow.lean` | PROVED for the repaired rule |

## Why the printed algorithm fails

Three particles in a line with colours `c0, c0, c1`, activated atomically one after another
(`Qtmc.deadTrace`, `Qtmc.deadActor`).  After 17 activations the first particle is `cE,null`, the middle
one `cS,c,0`, and the third, the leader, `cl,p,0` and expanded toward the middle one; no rule changes this
configuration.  The leader took the value of its child (line 31 of Algorithm 5) and went on to passing
(line 36) before the child had become `cnull`; line 30 of Algorithm 4 then no longer applies, since it asks
for a father coloured `cl,0/1`.  The prose (p. 21) lets only a non-leader father wait for its child.

## The repaired rule

`Qtmc.repaired` changes these lines (contract and ruling of 23 Dec 2026); the 23 colours are the same.

| | Printed line | Change |
|---|---|---|
| (a) | Alg. 3, line 5 | only if exactly two leaders are seen, both `cl,e` (prose, p. 17) |
| (b) | Alg. 5, lines 33-36 | an expanded leader waits while its child is `cS,c` |
| (c) | Alg. 5, lines 8-15 | a leader waits while another visible leader is `cl,e` |
| (d) | p. 24, "a contracted particle colored cC,c ... is also considered a leader" | for another particle: only if it is next to exactly two leader colours, adjacent to each other, one expanded toward it, and the observer is contracted |
| (e) | Alg. 4, line 16 | a particle with a value ends only below a father that passes this value (prose, p. 21) |
| (f) | Alg. 4, line 5 | if the father is `cC` and all its children have ended, the partner is the first child whose value is opposite to that of the grandfather |

In both rules "`p` has no children" and line 9 of Algorithm 4 are read for children only, not for a leader
father expanded toward `p`.  The free choices of the source (which of two contracted neighbours in
Algorithm 1, which child of a leader) are fixed in the frame of the particle.

## The subtree phase on trees

`Qtmc.Forest` is the family of election trees, `Qtmc.TState` a configuration on it, `Qtmc.Forest.dec` the
decision of a non-leader.  It uses the same functions `Qtmc.coreH`, `Qtmc.turnOf` and `Qtmc.rootH` as the
rule on views.  `Qtmc.Forest.Inv` is the invariant: below an ended particle all have ended with the same
value or none; the father of a `cC` passes; a child at work is the first that has not ended.  From it and
finite checks on colours, no step of another particle changes a decision once it is taken (`Qtmc.persist`),
so with Look and Move separate a Move carries out the decision that a new Look would give (`Qtmc.no_stale`).
A leader that is not expanded toward a child may move on an old view; this is allowed for any colour that is
no ending colour and any target.
-/

namespace MobilityMatters.Survey.ConsensusAmoebots.Qtmc

open MobilityMatters MobilityMatters.Matter
open MobilityMatters.Assemble.Matter MobilityMatters.Assemble.Matter.Silbot
open Survey.LeaderElectionAmoebots.SilbotLesc

/-! ## The 23 colours (Table 1, p. 16) -/

/-- The colours of Table 1; the Boolean is the represented value (`false` is `c0`). -/
inductive Hue where
  /-- initial colour -/
  | c (b : Bool)
  /-- leader -/
  | l (b : Bool)
  /-- elected leader that waits for the other leaders -/
  | le (b : Bool)
  /-- leader, passing -/
  | lp (b : Bool)
  /-- non-leader, passing -/
  | p (b : Bool)
  /-- child in a switch -/
  | S (b : Bool)
  /-- ended -/
  | E (b : Bool)
  /-- decided -/
  | T (b : Bool)
  /-- leader, father in a cancellation -/
  | lC
  /-- non-leader, father in a cancellation -/
  | C
  /-- child in a cancellation -/
  | Cc
  /-- leader without a value -/
  | ln
  /-- non-leader without a value -/
  | n
  /-- ended without a value -/
  | En
  /-- decided: a tie -/
  | Tn
  deriving DecidableEq

/-- The number of a colour. -/
def enc : Hue → Fin 23
  | .c b => if b then 1 else 0
  | .l b => if b then 3 else 2
  | .le b => if b then 5 else 4
  | .lp b => if b then 7 else 6
  | .p b => if b then 9 else 8
  | .S b => if b then 11 else 10
  | .E b => if b then 13 else 12
  | .T b => if b then 15 else 14
  | .lC => 16 | .C => 17 | .Cc => 18 | .ln => 19 | .n => 20 | .En => 21 | .Tn => 22

/-- The colour with a given number. -/
def hueOf : Fin 23 → Hue
  | 0 => .c false | 1 => .c true | 2 => .l false | 3 => .l true | 4 => .le false | 5 => .le true
  | 6 => .lp false | 7 => .lp true | 8 => .p false | 9 => .p true | 10 => .S false | 11 => .S true
  | 12 => .E false | 13 => .E true | 14 => .T false | 15 => .T true
  | 16 => .lC | 17 => .C | 18 => .Cc | 19 => .ln | 20 => .n | 21 => .En | _ => .Tn

@[simp] theorem hueOf_enc (h : Hue) : hueOf (enc h) = h := by
  cases h <;> first | rfl | (rename_i b; cases b <;> rfl)

@[simp] theorem enc_hueOf : ∀ k : Fin 23, enc (hueOf k) = k := by decide

theorem enc_injective : Function.Injective enc := fun a b h => by
  rw [← hueOf_enc a, h, hueOf_enc]

namespace Hue

/-- The represented value `p.ic` (p. 24): `none` is the source's `null`. -/
def ic : Hue → Option Bool
  | c b | l b | le b | lp b | p b | S b | E b | T b => some b
  | _ => none

/-- The leader colours. -/
def isLead : Hue → Bool
  | l _ | le _ | lp _ | lC | ln => true
  | _ => false

/-- `c0`, `c1`. -/
def isOrd : Hue → Bool | c _ => true | _ => false
/-- `cl,e,0`, `cl,e,1`. -/
def isLe : Hue → Bool | le _ => true | _ => false
/-- The ending colours. -/
def isEnd : Hue → Bool | E _ | En => true | _ => false
/-- An ending colour with a value. -/
def isEndV : Hue → Bool | E _ => true | _ => false
/-- The decision colours. -/
def isT : Hue → Bool | T _ | Tn => true | _ => false
/-- The passing colours. -/
def isPass : Hue → Bool | lp _ | p _ => true | _ => false
/-- The colours without a value of a father that waits for a switch. -/
def isNull : Hue → Bool | ln | n => true | _ => false
/-- The colours of the father in a cancellation. -/
def isCanc : Hue → Bool | lC | C => true | _ => false
/-- The colours of the child in a switch. -/
def isS : Hue → Bool | S _ => true | _ => false

end Hue

/-- Two represented values that exist and differ. -/
def opp : Option Bool → Option Bool → Bool
  | some a, some b => a != b
  | _, _ => false

/-- Two represented values that exist and agree. -/
def same : Option Bool → Option Bool → Bool
  | some a, some b => a == b
  | _, _ => false

/-! ## The view in local coordinates -/

/-- A visible particle: its colour, and `none` (contracted), `some none` (expanded toward a node that
is not visible) or `some (some z)` (expanded toward `z`). -/
structure LCell where
  /-- colour -/
  hue : Hue
  /-- expansion -/
  ext : Option (Option Node)
  deriving DecidableEq

/-- A view: the visible particles in local coordinates; the observer is at `0`. -/
abbrev LMap := Node → Option LCell

/-- The six directions, counter-clockwise. -/
def dirs : List (ZMod 6) := [0, 1, 2, 3, 4, 5]

/-- The nodes within two hops of `0`. -/
def ball : List Node :=
  [(0, 0), (1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1),
    (2, 0), (1, 1), (0, 2), (-1, 2), (-2, 2), (-2, 1), (-2, 0), (-1, -1), (0, -2), (1, -2), (2, -2),
    (2, -1)]

/-- Adjacent nodes. -/
def adjB (a b : Node) : Bool := dirs.any fun d => a + dirVec d == b

/-- Nodes at distance at most two. -/
def near2 (a b : Node) : Bool := ball.any fun z => a + z == b

/-- The direction from `a` to its neighbour `b`. -/
def dirTo (a b : Node) : ZMod 6 := (dirs.find? fun d => a + dirVec d == b).getD 0

/-- A visible particle of the model, at the local position `z`. -/
def cellIn (z : Node) (s : Seen 23) : LCell :=
  ⟨hueOf s.colour, if s.expanded then
    some ((dirs.find? fun d => s.toward d).map fun d => z + dirVec d) else none⟩

/-- The view of the model, in local coordinates. -/
def lmap (v : ColView 23) : LMap := fun z =>
  if z = 0 then some ⟨hueOf (v.own.getD 0), if v.expanded then
      some ((dirs.find? fun d => v.toward d).map dirVec) else none⟩
  else match dirs.find? fun d => dirVec d == z with
    | some d => (v.near d).map (cellIn z)
    | none => match (dirs.flatMap fun d => dirs.map fun e => (d, e)).find?
        fun de => dirVec de.1 + dirVec de.2 == z with
      | some de => (v.far de.1 de.2).map (cellIn z)
      | none => none

/-! ## The rule -/

/-- Where the rule departs from the pseudocode as printed; `printed` and `repaired` below. -/
structure Opts where
  /-- (a) line 5 of Algorithm 3 as in the prose of p. 17: exactly two leaders, both `cl,e` -/
  prose5 : Bool
  /-- (b) an expanded leader waits while its child is `cS,c` (Alg. 5, lines 33-36) -/
  waitS : Bool
  /-- (c) three leaders: wait while one of them is `cl,e` (Alg. 5, lines 8-15) -/
  waitE : Bool
  /-- (d) when another particle coloured `cC,c` counts as a leader (p. 24) -/
  leadCc : Bool
  /-- (e) a particle with a value ends only below a father that passes this value (Alg. 4, line 16) -/
  endPass : Bool
  /-- (f) the partner of an ended cancellation is chosen by the value of the grandfather (Alg. 4, line 5) -/
  partner : Bool

/-- The pseudocode as printed. -/
def printed : Opts := ⟨false, false, false, false, false, false⟩
/-- The pseudocode, with line 5 of Algorithm 3 read as in the prose of p. 17. -/
def printedProse : Opts := ⟨true, false, false, false, false, false⟩
/-- The repaired algorithm of this file (ours, not the source's). -/
def repaired : Opts := ⟨true, true, true, true, true, true⟩

/-! ## The non-leader rule as a function of colours -/

/-- What a father reads of its children, in clockwise order: there are none; all have ended, and whether
some of them have the value 0 and the value 1; or the first one that has not ended. -/
inductive Summ where
  | empty
  | ended (h0 h1 : Bool)
  | first (h : Hue)
  deriving DecidableEq

/-- The summary of the colours of the children. -/
def summ (K : List Hue) : Summ :=
  if K = [] then .empty else match K.find? fun h => !h.isEnd with
    | some h => .first h
    | none => .ended (K.any (· == .E false)) (K.any (· == .E true))

/-- Lines 9-16 of Algorithm 4: all children have ended. -/
def coreEnd (O : Opts) (fc c : Hue) (h0 h1 : Bool) : Option Hue :=
  let pass := fc.isPass && same fc.ic c.ic
  let more : Bool := match c.ic with
    | some b => pass && (if b then h0 else h1)
    | none => c == .n && (h0 || h1)
  if more then (if c.ic = none then none else some .C)
  else match c with
    | .c b | .E b | .p b =>
      if fc.isNull ∧ c.isPass = false then some (.S b)
      else if fc.isCanc ∧ c.isPass = false then some .Cc
      else if O.endPass ∧ ¬ pass then none
      else if c.isEnd ∨ (if b then h0 else h1) then none else some (.E b)
    | .n => some .En
    | _ => none

/-- Lines 18-30 of Algorithm 4: `q` is the colour of the first child that has not ended, if any. -/
def coreRun (fc c : Hue) (q : Option Hue) : Option Hue :=
  let pass := fc.isPass && same fc.ic c.ic
  match q with
  | some (.S b) => if c = .n then some (.c b) else none
  | _ =>
    if fc.isPass ∧ (pass ∨ c = .C) then
      match c, q with
      | .c b, some (.c b') => if b = b' then some (.p b) else some .C
      | .p b, some (.c b') => if b = b' then none else some .C
      | .C, some .Cc => some .n
      | _, _ => none
    else if fc.isCanc then
      match c with | .c _ | .E _ => some .Cc | _ => none
    else if fc.isNull then
      match c with | .Cc => some .n | .c b | .E b => some (.S b) | _ => none
    else
      match fc, c with
      | .l _, .S _ | .c _, .S _ => some .n
      | _, _ => none

/-- Lines 6-30 of Algorithm 4: the new colour of a non-leader of colour `c` whose father has colour `fc`
and whose children have the summary `s`. -/
def coreH (O : Opts) (fc c : Hue) (s : Summ) : Option Hue :=
  match s with
  | .first h => coreRun fc c (some h)
  | .empty => if (fc.isPass && same fc.ic c.ic) ∨ c = .n then
        match c with | .c b => some (.E b) | .n => some .En | _ => none
      else if c = .C ∨ c.isS ∨ c = .Cc then coreRun fc c none else coreEnd O fc c false false
  | .ended h0 h1 => if c = .C ∨ c.isS ∨ c = .Cc then coreRun fc c none else coreEnd O fc c h0 h1

/-- Line 5 of Algorithm 4 with repair (f): the child, among `K` in clockwise order, that takes part in the
current operation of a father of colour `fc`; `gi` is the value of the father of this father. -/
def turnOf {α : Type} (O : Opts) (fc : Hue) (gi : Option Bool) (K : List α) (h : α → Hue) : Option α :=
  if O.partner && fc == .C && K.all fun z => (h z).isEnd then K.find? fun z => opp gi (h z).ic
  else match K.find? fun z => !(h z).isEnd with
    | some z => some z
    | none => K.find? fun z => !(h z == .En)

/-- Lines 29-36 of Algorithm 5: the new colour of a leader of colour `c` that is expanded toward a particle
of colour `qc`, and whether it contracts back. -/
def rootH (O : Opts) (c qc : Hue) : Option (Hue × Bool) :=
  match c with
  | .lC => if qc = .Cc then some (.ln, false) else none
  | .ln => match qc with
    | .S b => some (.l b, false)
    | .ln | .En => some (.ln, true)
    | _ => none
  | .l b | .lp b =>
    if O.waitS ∧ qc.isS then none
    else if opp (some b) qc.ic then some (.lC, false)
    else if qc.isEnd then some (.l b, true)
    else if same (some b) qc.ic ∧ c ≠ .lp b then some (.lp b, false)
    else none
  | _ => none

/-- A movement in local coordinates. -/
inductive LMv where
  | stay | back | go (z : Node)
  deriving DecidableEq

/-- An action in local coordinates. -/
structure LAct where
  /-- the new colour -/
  re : Option Hue
  /-- the movement -/
  mv : LMv
  /-- the declaration -/
  halt : Bool
  deriving DecidableEq

/-- Do nothing. -/
def nop : LAct := ⟨none, .stay, false⟩
/-- Take a colour. -/
def take (h : Hue) : LAct := ⟨some h, .stay, false⟩

section Rule
variable (O : Opts) (m : LMap)

/-- The colour on `z`. -/
def hue (z : Node) : Option Hue := (m z).map LCell.hue
/-- A test on the colour on `z`; false on an empty node. -/
def hueB (P : Hue → Bool) (z : Node) : Bool := match m z with | some c => P c.hue | none => false
/-- The represented value on `z`. -/
def icAt (z : Node) : Option Bool := (m z).bind fun c => c.hue.ic
/-- A contracted particle is on `z`. -/
def con (z : Node) : Bool := match m z with | some c => c.ext == none | none => false
/-- The visible target of the particle on `z`. -/
def tgt (z : Node) : Option Node := (m z).bind fun c => c.ext.join
/-- The particles next to `z`. -/
def nb (z : Node) : List Node := (dirs.map fun d => z + dirVec d).filter fun y => (m y).isSome
/-- The visible particles, the observer included. -/
def vis : List Node := ball.filter fun y => (m y).isSome
/-- The visible particles other than the observer. -/
def others : List Node := (vis m).filter fun y => y != 0

/-- `z` is a leader, as far as the observer can see (p. 24 and repair (d)). -/
def leader (z : Node) : Bool :=
  hueB m Hue.isLead z || (hueB m (· == .Cc) z &&
    if O.leadCc && z != 0 then con m z && con m 0 &&
      (match (nb m z).filter (hueB m Hue.isLead) with
        | [a, b] => adjB a b && (tgt m a == some z || tgt m b == some z)
        | _ => false)
    else con m z &&
      (match (vis m).filter fun y => y != z && hueB m Hue.isLead y && near2 y z with
        | [a, b] => tgt m a == some z || tgt m b == some z
        | _ => false))

/-- The non-leaders expanded toward `y`. -/
def kids (y : Node) : List Node := (nb m y).filter fun z => tgt m z == some y && !leader O m z

/-- The leader whose child the contracted non-leader `q` is (pp. 17-18). -/
def lfather (q : Node) : Option Node :=
  match (nb m q).filter (leader O m) with
  | [x] => some x
  | [a, b] => if adjB a b then
      if (dirTo a b - dirTo a q).val < (dirTo b a - dirTo b q).val then some a else some b
    else none
  | _ => none

/-- The contracted children of the leader `x`. -/
def lkids (x : Node) : List Node :=
  (nb m x).filter fun z => con m z && !leader O m z && lfather O m z == some x

/-- The children of the non-leader `y`, clockwise from its father. -/
def order (y : Node) : List Node :=
  match (match m y with
    | none => none | some ⟨_, none⟩ => lfather O m y | some ⟨_, some t⟩ => t) with
  | none => kids O m y
  | some t => (dirs.map fun k => y + dirVec (dirTo y t - k)).filter fun z => decide (z ∈ kids O m y)

/-- The contracted nodes within two hops of `x` are pairwise adjacent. -/
def clique (x : Node) : Bool :=
  let L := (vis m).filter fun z => con m z && near2 z x
  L.all fun a => L.all fun b => a == b || adjB a b

/-- The observer is an elected leader (p. 11). -/
def elected : Bool := con m 0 && clique m 0

/-- The number of contracted neighbours of the node in direction `d`. -/
def degC (d : ZMod 6) : ℕ := (dirs.filter fun e => con m (dirVec d + dirVec e)).length

/-- Algorithm 1, leader election. -/
def le : LAct :=
  if elected m then nop else
  let T := dirs.filter fun d => con m (dirVec d)
  match dirs.find? fun d => T.all (fun e => e == d || e == d + 1) && decide (d ∈ T) with
  | some d => ⟨none, .go (dirVec d), false⟩
  | none => match dirs.find? fun d => T.all (fun e => e == d - 1 || e == d || e == d + 1) &&
      decide (d - 1 ∈ T ∧ d ∈ T ∧ d + 1 ∈ T) && decide (2 < degC m (d - 1) ∧ 3 < degC m d ∧
        2 < degC m (d + 1)) with
    | some d => ⟨none, .go (dirVec d), false⟩
    | none => nop

/-- Lines 6-30 of Algorithm 4: the observer has colour `c`, its father is on `f`. -/
def nlCore (c : Hue) (f : Node) : LAct :=
  match hue m f with
  | none => nop
  | some fc => match coreH O fc c (summ ((order O m 0).filterMap (hue m))) with
    | some h => take h
    | none => nop

/-- Line 5 of Algorithm 4 with repair (f): the observer is the child of the non-leader `f` that takes
part in the current operation. -/
def isTurn (f : Node) : Bool :=
  let g := match m f with
    | some ⟨_, some t⟩ => t
    | _ => (nb m f).find? fun x => leader O m x && tgt m x == some f
  turnOf O ((hue m f).getD .n) (g.bind (icAt m)) (order O m f) (fun z => (hue m z).getD .n) == some 0

/-- Algorithm 4, non-leaders. -/
def nl (c : Hue) : LAct :=
  if c.isOrd ∧ con m 0 ∧ ¬ (nb m 0).any (leader O m) then le m else
  match (m 0).bind LCell.ext with
  | some none => nop
  | some (some t) =>
    if leader O m t then (if hueB m Hue.isLe t then nop else ⟨none, .back, false⟩)
    else if con m t ∧ clique m t ∧ lfather O m t = none then nop
    else if c = .En then nop
    else if isTurn O m t then nlCore O m c t else nop
  | none =>
    if c = .En then nop else
    match (nb m 0).find? fun x => leader O m x && tgt m x == some 0 with
    | some x => nlCore O m c x
    | none => nop

/-- Line 1 of Algorithm 5 for the leader on `x`. -/
def idle (x : Node) : Bool :=
  con m x && (nb m x).all (fun z => tgt m z != some x) && (lkids O m x).all (hueB m Hue.isEnd)

/-- Line 2 of Algorithm 5: the ended children with which the leader on `x` can still operate. -/
def open2 (x : Node) : List Node :=
  (lkids O m x).filter fun q => opp (icAt m x) (icAt m q) ||
    (hueB m (· == .ln) x && hueB m Hue.isEndV q)

/-- Lines 10-15 of Algorithm 5: the observer has colour `c`, the other leaders are on `a` and `b`,
and `b` has no value if one of them has none. -/
def three (c : Hue) (a b : Node) : LAct :=
  if hue m a = some c ∧ hue m b = some c then
    match c with | .l x => take (.T x) | .ln => take .Tn | _ => nop
  else match c.ic with
    | none => nop
    | some x =>
      if hue m b = some .ln ∧ (hue m a = some .ln ∨ icAt m a = some x) then take (.T x)
      else if opp c.ic (icAt m a) ∧ hue m b = some .ln then ⟨some .lC, .go a, false⟩
      else if opp c.ic (icAt m a) ∧ icAt m a = icAt m b then
        ⟨some .lC, .go (if dirTo 0 b - dirTo 0 a = 1 then a else b), false⟩
      else nop

/-- Algorithm 5, leaders. -/
def ld (c : Hue) : LAct :=
  if idle O m 0 then
    match open2 O m 0 with
    | q :: _ => ⟨if c.ic = none then none else some .lC, .go q, false⟩
    | [] => match (others m).filter (leader O m) with
      | [] => match c with | .l b => take (.T b) | .ln => take .Tn | _ => nop
      | [a, b] =>
        if (O.waitE ∧ (hueB m Hue.isLe a ∨ hueB m Hue.isLe b)) ∨
            ¬ (idle O m a ∧ idle O m b ∧ open2 O m a = [] ∧ open2 O m b = []) then nop
        else if hue m a = some .ln then three m c b a else three m c a b
      | _ => nop
  else match (m 0).bind LCell.ext with
  | none =>
    match (nb m 0).find? fun x => leader O m x && tgt m x == some 0 with
    | some x =>
      match hue m x, c with
      | some .lC, .l _ => take .Cc
      | some .ln, .Cc => take .ln
      | _, _ => nop
    | none => match (lkids O m 0).find? (hueB m Hue.isOrd), c with
      | some q, .ln => ⟨none, .go q, false⟩
      | some q, .l b => ⟨some (if same (some b) (icAt m q) then .lp b else .lC), .go q, false⟩
      | _, _ => nop
  | some none => nop
  | some (some t) =>
    match (hue m t).bind (rootH O c) with
    | some (h, back) => ⟨some h, if back then .back else .stay, false⟩
    | none => nop

/-- Algorithm 3 for an observer of colour `c`. -/
def main (c : Hue) : LAct :=
  let L := (others m).filter (leader O m)
  let K := (others m).filter (con m)
  match c, (if c.isOrd && elected m && L.all (hueB m Hue.isLe) then c.ic else none) with
  | _, some b => take (.le b)
  | _, none =>
  match (if con m 0 && leader O m 0 && (!O.prose5 || (L.length == 1 && c.isLe)) then K else []) with
  | q :: rest =>
    if rest = [] ∧ leader O m q ∧ (O.prose5 → hueB m Hue.isLe q) then
      ⟨some (match c.ic with | some b => .c b | none => .n), .go q, false⟩
    else other L K
  | [] => other L K
where
  /-- lines 6-14 of Algorithm 3 -/
  other (L K : List Node) : LAct :=
    match c with
    | .le b => if L.length = 2 ∨ (L = [] ∧ K = []) then take (.l b) else nop
    | _ =>
      match (if c.isT then some c else ((nb m 0).filterMap (hue m)).find? Hue.isT) with
      | some t =>
        if c = t ∧ (nb m 0).all (hueB m (· == t)) then ⟨none, .stay, true⟩
        else if con m 0 then (if c = t then nop else take t)
        else ⟨some t, .back, false⟩
      | none => if leader O m 0 then ld O m c else nl O m c

/-- The rule on a view in local coordinates. -/
def rule : LAct := match m 0 with | some c => main O m c.hue | none => nop

end Rule

/-- An action of the model. -/
def toAct (a : LAct) : Act 23 (ZMod 6) :=
  ⟨a.re.map enc, match a.mv with | .stay => .stay | .back => .back | .go z => .expand (dirTo 0 z),
    a.halt⟩

/-- The verdict of a colour. -/
def verdict : Hue → Verdict | .T true => .one | .Tn => .tie | _ => .zero

/-- **Algorithm QTMC** (Algorithms 3 to 5, pp. 24-26) with the departures `O`. -/
abbrev qtmc (O : Opts) : Algo where
  q := 23
  c0 := enc (.c false)
  c1 := enc (.c true)
  ne := by decide
  dec k := verdict (hueOf k)
  rule v := toAct (rule O (lmap v))

/-! ## The view in local coordinates is the configuration around the observer -/

theorem find_uniq {α : Type} {L : List α} {P : α → Bool}
    (h : ∀ a ∈ L, ∀ b ∈ L, P a = true → P b = true → a = b) {a : α} :
    L.find? P = some a ↔ a ∈ L ∧ P a = true := by
  constructor
  · intro e
    exact ⟨List.mem_of_find?_eq_some e, List.find?_some e⟩
  · rintro ⟨h1, h2⟩
    cases e : L.find? P with
    | none => exact absurd h2 (by simpa using List.find?_eq_none.1 e a h1)
    | some b => rw [h b (List.mem_of_find?_eq_some e) a h1 (List.find?_some e) h2]

theorem mem_dirs : ∀ d : ZMod 6, d ∈ dirs := by decide

theorem ball_two : ∀ z ∈ ball, ∃ d e, z = dirVec d + dirVec e := by decide +kernel

theorem two_ball : ∀ d e, dirVec d + dirVec e ∈ ball := by decide +kernel

theorem one_ball : ∀ d, dirVec d ∈ ball := by decide +kernel

theorem visible_iff (o : LocalOrientation) (h y : Node) :
    visible h y ↔ ∃ z ∈ ball, h + vbPsi o z = y := by
  constructor
  · rintro ⟨d, e, rfl⟩
    obtain ⟨d, rfl⟩ := vb_toGlobal_surj o d
    obtain ⟨e, rfl⟩ := vb_toGlobal_surj o e
    exact ⟨_, two_ball d e, by rw [vbPsi_add, vbPsi_dirVec, vbPsi_dirVec, add_assoc]⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨d, e, rfl⟩ := ball_two z hz
    exact ⟨_, _, by rw [vbPsi_add, vbPsi_dirVec, vbPsi_dirVec, ← add_assoc]⟩

theorem psi_cancel (o : LocalOrientation) (h : Node) {a b : Node} (e : h + vbPsi o a = h + vbPsi o b) :
    a = b := vbPsi_injective o (add_left_cancel e)

section Bridge
variable {ι : Type}

/-- Particle `j` as the observer `i` with frame `o` sees it. -/
def cellOf (s : CState ι 23) (i : ι) (o : LocalOrientation) (j : ι) : LCell :=
  ⟨hueOf (s.colour j), (s.shape j).tail.map fun y =>
    ball.find? fun z => decide ((s.shape i).head + vbPsi o z = y)⟩

/-- Distinct particles are on distinct nodes, and an expansion goes to a neighbour. -/
structure Sound (s : CState ι 23) : Prop where
  inj : ∀ i j, (s.shape i).head = (s.shape j).head → i = j
  adj : ∀ i y, (s.shape i).tail = some y → ∃ d, y = (s.shape i).head + dirVec d

variable {s : CState ι 23} {i : ι} {o : LocalOrientation}

open scoped Classical in
theorem ext_eq (hs : Sound s) {j : ι} {z : Node}
    (hj : (s.shape j).head = (s.shape i).head + vbPsi o z) :
    (if decide (s.shape j).expanded = true then
      some ((dirs.find? fun d => towardOf (s.shape i).head o (s.shape j) d).map fun d => z + dirVec d)
      else none) = (cellOf s i o j).ext := by
  unfold cellOf Amp.expanded
  cases ht : (s.shape j).tail with
  | none => simp
  | some y =>
    obtain ⟨e, rfl⟩ := hs.adj j y ht
    obtain ⟨d0, rfl⟩ := vb_toGlobal_surj o e
    have key : (s.shape i).head + vbPsi o (z + dirVec d0) =
        (s.shape j).head + dirVec (o.toGlobal d0) := by
      rw [vbPsi_add, vbPsi_dirVec, hj, add_assoc]
    have ht' : ∀ d, towardOf (s.shape i).head o (s.shape j) d = true ↔
        d = d0 ∧ visible (s.shape i).head ((s.shape j).head + dirVec (o.toGlobal d0)) := by
      intro d
      simp only [towardOf, ht, decide_eq_true_eq, Option.some.injEq]
      constructor
      · rintro ⟨w, rfl, h1, h2⟩
        exact ⟨(vb_toGlobal_injective o (vb_dirVec_inj _ _ (add_left_cancel h1))).symm, h2⟩
      · rintro ⟨rfl, h⟩
        exact ⟨_, rfl, rfl, h⟩
    rw [ite_eq_left (by simp)]
    simp only [Option.map_some, Option.some.injEq]
    ext a
    rw [find_uniq (by
      intro a _ b _ h1 h2
      exact psi_cancel o _ ((of_decide_eq_true h1).trans (of_decide_eq_true h2).symm))]
    simp only [Option.map_eq_some_iff, decide_eq_true_eq]
    constructor
    · rintro ⟨d, h1, rfl⟩
      obtain ⟨rfl, h2⟩ := (ht' d).1 (List.find?_some h1)
      obtain ⟨b, h3, h4⟩ := (visible_iff o _ _).1 h2
      have := psi_cancel o _ (h4.trans key.symm)
      subst this
      exact ⟨h3, key⟩
    · rintro ⟨h1, h2⟩
      have := psi_cancel o _ (h2.trans key.symm)
      subst this
      refine ⟨d0, (find_uniq ?_).2 ⟨mem_dirs _, (ht' _).2 ⟨rfl, (visible_iff o _ _).2 ⟨_, h1, h2⟩⟩⟩, rfl⟩
      intro a _ b _ h1 h2
      exact ((ht' a).1 h1).1.trans ((ht' b).1 h2).1.symm

open scoped Classical in
theorem seen_iff (hs : Sound s) (x : Node) (σ : Seen 23) :
    seenAt s i o x = some σ ↔ ∃ j, j ≠ i ∧ (s.shape j).head = x ∧
      σ = ⟨s.colour j, decide (s.shape j).expanded, towardOf (s.shape i).head o (s.shape j)⟩ := by
  unfold seenAt
  constructor
  · intro h
    split at h
    · next hx =>
      exact ⟨hx.choose, hx.choose_spec.1, hx.choose_spec.2, (Option.some.inj h).symm⟩
    · cases h
  · rintro ⟨j, h1, h2, rfl⟩
    have hx : ∃ j, j ≠ i ∧ (s.shape j).head = x := ⟨j, h1, h2⟩
    have hj : hx.choose = j := hs.inj _ _ (hx.choose_spec.2.trans h2.symm)
    rw [dite_eq_left hx, hj]

theorem cellIn_iff (hs : Sound s) {z : Node} (hz : z ≠ 0) (c : LCell) :
    (seenAt s i o ((s.shape i).head + vbPsi o z)).map (cellIn z) = some c ↔
      ∃ j, (s.shape j).head = (s.shape i).head + vbPsi o z ∧ c = cellOf s i o j := by
  simp only [Option.map_eq_some_iff, seen_iff hs]
  constructor
  · rintro ⟨σ, ⟨j, h1, h2, rfl⟩, rfl⟩
    exact ⟨j, h2, by simp only [cellIn, ext_eq hs h2]; rfl⟩
  · rintro ⟨j, h2, rfl⟩
    refine ⟨_, ⟨j, ?_, h2, rfl⟩, by simp only [cellIn, ext_eq hs h2]; rfl⟩
    rintro rfl
    have : vbPsi o z = vbPsi o 0 := by rw [vbPsi_zero]; exact left_eq_add.1 h2
    exact hz (vbPsi_injective o this)

open scoped Classical in
/-- **The view**: the observer sees exactly the particles within two hops. -/
theorem lmap_iff (hs : Sound s) (z : Node) (c : LCell) :
    lmap (cview true s i o) z = some c ↔
      z ∈ ball ∧ ∃ j, (s.shape j).head = (s.shape i).head + vbPsi o z ∧ c = cellOf s i o j := by
  unfold lmap
  by_cases hz : z = 0
  · subst hz
    have h0 : (s.shape i).head = (s.shape i).head + vbPsi o 0 := by rw [vbPsi_zero, add_zero]
    have he := ext_eq (o := o) hs h0
    simp only [zero_add] at he
    simp only [ite_true, cview, Option.getD_some, he]
    constructor
    · rintro ⟨⟩
      exact ⟨by decide, i, h0, rfl⟩
    · rintro ⟨-, j, h1, rfl⟩
      rw [hs.inj j i (h1.trans h0.symm)]
      rfl
  · rw [ite_eq_right hz]
    have hb1 : ∀ d, dirVec d = z → z ∈ ball := fun d h => h ▸ one_ball d
    split
    · next d hd =>
      have hd' : dirVec d = z := by simpa using List.find?_some hd
      have : (cview true s i o).near d = seenAt s i o ((s.shape i).head + vbPsi o z) := by
        simp only [cview, Amp.neighbour, ← hd', vbPsi_dirVec]
      rw [this, cellIn_iff hs hz]
      exact ⟨fun h => ⟨hb1 d hd', h⟩, fun h => h.2⟩
    · split
      · next de hd =>
        have hd' : dirVec de.1 + dirVec de.2 = z := by simpa using List.find?_some hd
        have : (cview true s i o).far de.1 de.2 = seenAt s i o ((s.shape i).head + vbPsi o z) := by
          simp only [cview, Amp.neighbour, ← hd', vbPsi_add, vbPsi_dirVec, add_assoc]
        rw [this, cellIn_iff hs hz]
        exact ⟨fun h => ⟨hd' ▸ two_ball _ _, h⟩, fun h => h.2⟩
      · next hn =>
        constructor
        · intro h; cases h
        · rintro ⟨h1, -⟩
          obtain ⟨d, e, rfl⟩ := ball_two z h1
          have := List.find?_eq_none.1 hn (d, e) (by
            simp only [List.mem_flatMap, List.mem_map]
            exact ⟨d, mem_dirs d, e, mem_dirs e, rfl⟩)
          simp at this

end Bridge

/-! ## Theorem 16 fails for the algorithm as printed -/

/-- Three particles on `(0,0), (1,0), (2,0)`: for each the first coordinate of its expansion target,
and its colour. -/
structure Tri where
  /-- first particle -/
  a : Option ℤ × Hue
  /-- second particle -/
  b : Option ℤ × Hue
  /-- third particle -/
  c : Option ℤ × Hue
  deriving DecidableEq

/-- The entry of a particle. -/
def Tri.at (s : Tri) : Fin 3 → Option ℤ × Hue | 0 => s.a | 1 => s.b | 2 => s.c

/-- The view of particle `i` in the frame `⟨0, false⟩`. -/
def Tri.view (s : Tri) (i : Fin 3) : LMap := fun z =>
  if z.2 = 0 then
    (([0, 1, 2] : List (Fin 3)).find? fun j => (j.val : ℤ) == i.val + z.1).map fun j =>
      ⟨(s.at j).2, (s.at j).1.map fun x => ball.find? fun y => ((i.val : ℤ), (0 : ℤ)) + y == (x, 0)⟩
  else none

/-- An expansion goes to a neighbour. -/
def Tri.wf (s : Tri) : Bool := ([0, 1, 2] : List (Fin 3)).all fun j =>
  match (s.at j).1 with
  | none => true
  | some x => (x == j.val + 1 || x == j.val - 1) && ([0, 1, 2] : List (Fin 3)).any fun k => (k.val : ℤ) == x

/-- `s'` results from `s` by an atomic activation of `i` in which no expansion is prevented. -/
def Tri.goes (O : Opts) (s : Tri) (i : Fin 3) (s' : Tri) : Bool :=
  (([0, 1, 2] : List (Fin 3)).all fun j => j == i || s'.at j == s.at j) &&
  let r := rule O (s.view i)
  let h := r.re.getD (s.at i).2
  match (s.at i).1, r.mv with
  | none, .go z => (z == (1, 0) || z == (-1, 0)) &&
      (([0, 1, 2] : List (Fin 3)).all fun j => !((j.val : ℤ) == i.val + z.1 && (s.at j).1 == some (i.val : ℤ))) &&
      s'.at i == (some (i.val + z.1), h)
  | none, _ => s'.at i == (none, h)
  | some _, .back => s'.at i == (none, h)
  | some x, _ => s'.at i == (some x, h)

/-- The configuration `σ` is `s`, and no decision is pending. -/
structure Is (σ : CState (Fin 3) 23) (s : Tri) : Prop where
  shape : ∀ i, σ.shape i = ⟨((i.val : ℤ), 0), (s.at i).1.map fun x => (x, 0)⟩
  colour : ∀ i, σ.colour i = enc (s.at i).2
  pending : ∀ i, σ.pending i = none

theorem mem3 : ∀ j : Fin 3, j ∈ ([0, 1, 2] : List (Fin 3)) := by decide

theorem Tri.wf_at {s : Tri} (h : s.wf = true) {j : Fin 3} {x : ℤ} (hx : (s.at j).1 = some x) :
    (x = j.val + 1 ∨ x = j.val - 1) ∧ ∃ k : Fin 3, (k.val : ℤ) = x := by
  have := List.all_eq_true.1 h j (mem3 j)
  simp only [hx, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at this
  exact ⟨this.1, this.2.imp fun _ h => h.2⟩

theorem psi_id (z : Node) : vbPsi ⟨0, false⟩ z = z := by
  have h0 : dirVec (LocalOrientation.toGlobal ⟨0, false⟩ 0) = (1, 0) := by decide
  have h1 : dirVec (LocalOrientation.toGlobal ⟨0, false⟩ 1) = (0, 1) := by decide
  simp [vbPsi, h0, h1]

theorem Is.sound {σ : CState (Fin 3) 23} {s : Tri} (h : Is σ s) (hw : s.wf = true) : Sound σ := by
  constructor
  · intro i j e
    rw [h.shape, h.shape] at e
    have := congrArg Prod.fst e
    exact Fin.ext (by simpa using this)
  · intro i y e
    rw [h.shape] at e ⊢
    simp only [Option.map_eq_some_iff] at e
    obtain ⟨x, hx, rfl⟩ := e
    rcases (Tri.wf_at hw hx).1 with rfl | rfl
    · exact ⟨0, by simp [dirVec]⟩
    · exact ⟨3, by simp [dirVec, sub_eq_add_neg]⟩

theorem Is.view {σ : CState (Fin 3) 23} {s : Tri} (h : Is σ s) (hw : s.wf = true) (i : Fin 3) :
    lmap (cview true σ i ⟨0, false⟩) = s.view i := by
  have hc : ∀ j, cellOf σ i ⟨0, false⟩ j = ⟨(s.at j).2, (s.at j).1.map fun x =>
      ball.find? fun y => ((i.val : ℤ), (0 : ℤ)) + y == (x, 0)⟩ := by
    intro j
    simp only [cellOf, h.shape, h.colour, hueOf_enc, psi_id, Option.map_map]
    rfl
  funext z
  ext c
  rw [lmap_iff (h.sound hw)]
  simp only [h.shape, psi_id, hc, Tri.view]
  obtain ⟨a, b⟩ := z
  simp only [Prod.mk_add_mk, zero_add, Prod.mk.injEq]
  by_cases hb : b = 0
  · subst hb
    simp only [ite_true, and_true, Option.map_eq_some_iff]
    constructor
    · rintro ⟨-, j, h1, rfl⟩
      refine ⟨j, (find_uniq ?_).2 ⟨mem3 j, by simpa using h1⟩, rfl⟩
      intro p _ q _ h1 h2
      simp only [beq_iff_eq] at h1 h2
      exact Fin.ext (by omega)
    · rintro ⟨j, h1, rfl⟩
      have h2 := List.find?_some h1
      simp only [beq_iff_eq] at h2
      refine ⟨?_, j, h2, rfl⟩
      have hi := i.isLt
      have hj := j.isLt
      have : a = -2 ∨ a = -1 ∨ a = 0 ∨ a = 1 ∨ a = 2 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> decide
  · simp only [ite_eq_right hb, reduceCtorEq, iff_false]
    rintro ⟨-, j, ⟨-, h1⟩, -⟩
    exact hb h1.symm

theorem Is.act {O : Opts} {σ : CState (Fin 3) 23} {s s' : Tri} {i : Fin 3} (h : Is σ s)
    (hw : s.wf = true) (hg : s.goes O i s' = true) :
    Is (act (qtmc O) true (fun _ => ⟨0, false⟩) σ i) s' := by
  simp only [Tri.goes, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hg
  obtain ⟨hother, hi⟩ := hg
  -- it is enough to know the new shape and colour of `i`
  suffices H : ∃ x, nextShape σ.shape i (chosen (qtmc O) true (fun _ => ⟨0, false⟩) σ i).mv = some x ∧
      x = ⟨((i.val : ℤ), 0), (s'.at i).1.map fun x => (x, 0)⟩ ∧
      (chosen (qtmc O) true (fun _ => ⟨0, false⟩) σ i).recolour.getD (σ.colour i) = enc (s'.at i).2 by
    obtain ⟨x, h1, h2, h3⟩ := H
    rw [act_eq _ _ _ _ _ h.pending, h1]
    refine ⟨fun j => ?_, fun j => ?_, h.pending⟩
    · by_cases hj : j = i
      · subst hj; simp [h2]
      · simp only [Function.update_of_ne hj, h.shape, (hother j (mem3 j)).resolve_left hj]
    · by_cases hj : j = i
      · subst hj
        simp only [Function.update_self]
        exact h3
      · simp only [Function.update_of_ne hj, h.colour, (hother j (mem3 j)).resolve_left hj]
  have hcol : (chosen (qtmc O) true (fun _ => ⟨0, false⟩) σ i).recolour.getD (σ.colour i) =
      enc ((rule O (s.view i)).re.getD (s.at i).2) := by
    simp only [chosen, h.view hw i, toAct, h.colour]
    cases (rule O (s.view i)).re <;> rfl
  have hmv : (chosen (qtmc O) true (fun _ => ⟨0, false⟩) σ i).mv =
      resolveMv (σ.shape i) ⟨0, false⟩ (toAct (rule O (s.view i))).mv := by
    simp only [chosen, h.view hw i]
  rw [hcol, hmv]
  generalize rule O (s.view i) = r at hi ⊢
  obtain ⟨re, mv, ha⟩ := r
  cases ht : (s.at i).1 with
  | none =>
    have hs : (σ.shape i).tail = none := by rw [h.shape, ht]; rfl
    have hsh : σ.shape i = ⟨((i.val : ℤ), 0), none⟩ := by rw [h.shape, ht]; rfl
    cases mv with
    | stay =>
      simp only [ht, beq_iff_eq] at hi
      exact ⟨_, by simp only [toAct, resolveMv, nextShape, hs]; rfl, by rw [hi, hsh]; rfl, by rw [hi]⟩
    | back =>
      simp only [ht, beq_iff_eq] at hi
      exact ⟨_, by simp only [toAct, resolveMv, nextShape, hs]; rfl, by rw [hi, hsh]; rfl, by rw [hi]⟩
    | go z =>
      simp only [ht, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.all_eq_true,
        Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne] at hi
      obtain ⟨⟨hz, hfree⟩, hi⟩ := hi
      have hd : dirVec (LocalOrientation.toGlobal ⟨0, false⟩ (dirTo 0 z)) = z := by
        rcases hz with rfl | rfl <;> decide
      have hz2 : z.2 = 0 := by rcases hz with rfl | rfl <;> rfl
      have hn : (σ.shape i).neighbour ⟨0, false⟩ (dirTo 0 z) = ((i.val : ℤ) + z.1, 0) := by
        rw [Amp.neighbour, hd, hsh]
        ext <;> simp [hz2]
      have hadj : lattice.Adj (σ.shape i).head ((i.val : ℤ) + z.1, 0) := by
        rw [← hn]; exact Amp.neighbour_adj _ _ _
      have hf : ¬ edgeOccupied σ.shape (σ.shape i).head ((i.val : ℤ) + z.1, 0) := by
        rintro ⟨j, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
        · rw [hsh] at h1
          have : j = i := by
            rw [h.shape] at h1
            exact Fin.ext (by simpa using congrArg Prod.fst h1)
          subst this
          rw [hs] at h2; cases h2
        · rw [h.shape] at h1 h2
          rw [hsh] at h2
          simp only [Option.map_eq_some_iff, Prod.mk.injEq, and_true] at h1 h2
          obtain ⟨x, h3, rfl⟩ := h2
          exact (hfree j (mem3 j)).elim (fun h => h h1) (fun h => h h3)
      refine ⟨⟨((i.val : ℤ), 0), some ((i.val : ℤ) + z.1, 0)⟩, ?_, by rw [hi]; rfl, by rw [hi]⟩
      simp only [toAct, resolveMv, nextShape, hs, hn]
      rw [ite_eq_left ⟨hadj, hf⟩, hsh]
  | some x =>
    have hsh : σ.shape i = ⟨((i.val : ℤ), 0), some (x, 0)⟩ := by rw [h.shape, ht]; rfl
    obtain ⟨-, k, hk⟩ := Tri.wf_at hw ht
    have hocc : occupiedAt σ.shape (x, 0) := ⟨k, by rw [h.shape, ← hk]⟩
    cases mv with
    | back =>
      simp only [ht, beq_iff_eq] at hi
      exact ⟨_, by simp only [toAct, resolveMv, nextShape, hsh]; rfl, by rw [hi]; rfl, by rw [hi]⟩
    | stay =>
      simp only [ht, beq_iff_eq] at hi
      exact ⟨_, by simp only [toAct, resolveMv, nextShape, hsh]; rw [ite_eq_left hocc],
        by rw [hi]; rfl, by rw [hi]⟩
    | go z =>
      simp only [ht, beq_iff_eq] at hi
      exact ⟨_, by simp only [toAct, resolveMv, nextShape, hsh]; rw [ite_eq_left hocc],
        by rw [hi]; rfl, by rw [hi]⟩

/-- The run of the counterexample: the configurations before each activation. -/
def deadTrace : ℕ → Tri
  | 0 => ⟨(none, .c false), (none, .c false), (none, .c true)⟩
  | 1 => ⟨(some 1, .c false), (none, .c false), (none, .c true)⟩
  | 2 => ⟨(some 1, .c false), (none, .le false), (none, .c true)⟩
  | 3 => ⟨(some 1, .c false), (none, .le false), (none, .le true)⟩
  | 4 => ⟨(some 1, .c false), (some 2, .c false), (none, .le true)⟩
  | 5 => ⟨(some 1, .c false), (some 2, .c false), (none, .l true)⟩
  | 6 => ⟨(some 1, .c false), (none, .c false), (none, .l true)⟩
  | 7 => ⟨(some 1, .c false), (none, .c false), (some 1, .lC)⟩
  | 8 => ⟨(some 1, .c false), (none, .Cc), (some 1, .lC)⟩
  | 9 => ⟨(some 1, .c false), (none, .Cc), (some 1, .ln)⟩
  | 10 => ⟨(some 1, .c false), (none, .n), (some 1, .ln)⟩
  | 11 => ⟨(some 1, .S false), (none, .n), (some 1, .ln)⟩
  | 12 => ⟨(some 1, .S false), (none, .c false), (some 1, .ln)⟩
  | 13 => ⟨(some 1, .n), (none, .c false), (some 1, .ln)⟩
  | 14 => ⟨(some 1, .En), (none, .c false), (some 1, .ln)⟩
  | 15 => ⟨(some 1, .En), (none, .S false), (some 1, .ln)⟩
  | 16 => ⟨(some 1, .En), (none, .S false), (some 1, .l false)⟩
  | _ => ⟨(some 1, .En), (none, .S false), (some 1, .lp false)⟩

/-- The activations of the counterexample, then round robin. -/
def deadActor (j : ℕ) : Fin 3 :=
  if h : j < 17 then ([0, 1, 2, 1, 2, 1, 2, 1, 2, 1, 0, 1, 0, 0, 1, 2, 2] : List (Fin 3)).get ⟨j, h⟩
  else ⟨j % 3, Nat.mod_lt _ (by decide)⟩

theorem dead_wf : ∀ j < 18, (deadTrace j).wf = true := by decide +kernel

theorem dead_steps : ∀ j < 17, (deadTrace j).goes printed (deadActor j) (deadTrace (j + 1)) = true ∧
    (deadTrace j).goes printedProse (deadActor j) (deadTrace (j + 1)) = true := by decide +kernel

theorem dead_end : ∀ i, (deadTrace 17).goes printed i (deadTrace 17) = true ∧
    (deadTrace 17).goes printedProse i (deadTrace 17) = true := by decide +kernel

theorem dead_run {O : Opts} (hO : O = printed ∨ O = printedProse) (j : ℕ) :
    Is (crun (qtmc O) true (lineWorld 3 2) (atomicRun deadActor) (2 * j)) (deadTrace j) := by
  have hlast : ∀ j, 17 ≤ j → deadTrace j = deadTrace 17 := by
    intro j hj
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [Nat.add_comm]; rfl
  induction j with
  | zero =>
    refine ⟨fun i => ?_, fun i => ?_, fun i => rfl⟩
    · fin_cases i <;> rfl
    · fin_cases i <;> rfl
  | succ j ih =>
    rw [crun_atomic_succ]
    by_cases hj : j < 17
    · refine ih.act (dead_wf j (by omega)) ?_
      rcases hO with rfl | rfl
      · exact (dead_steps j hj).1
      · exact (dead_steps j hj).2
    · rw [hlast j (by omega)] at ih
      rw [hlast (j + 1) (by omega)]
      refine ih.act (dead_wf 17 (by omega)) ?_
      rcases hO with rfl | rfl
      · exact (dead_end _).1
      · exact (dead_end _).2

theorem dead_adm (O : Opts) : Adm majorityKind (qtmc O) (lineWorld 3 2) (atomicRun deadActor) := by
  refine atomicRun_adm _ _ (lineWorld 3 2) _ (fun _ => rfl) ?_
  intro i t
  refine ⟨3 * (t + 17) + i.val, by omega, ?_⟩
  have hi : i.val < 3 := i.isLt
  have : ¬ 3 * (t + 17) + i.val < 17 := by omega
  rw [deadActor, dite_eq_right this]
  exact Fin.ext (by simp only; omega)

/-- **Theorem 16 of [DiLuna2026Consensus] is false for QTMC as printed**, under both readings of line 5
of Algorithm 3: on three particles in a line with colours `c0, c0, c1` a run with atomic activations
stops in a configuration without a decision. -/
theorem printed_fails {O : Opts} (hO : O = printed ∨ O = printedProse) :
    ¬ CSolves majorityKind (qtmc O) (lineWorld 3 2) := by
  rintro ⟨-, h⟩
  obtain ⟨hq, t, hd, col, hcol, -⟩ := h _ (dead_adm O)
  have hu : ∀ i, (crun (qtmc O) true (lineWorld 3 2) (atomicRun deadActor) (2 * (t + 17))).colour i = col :=
    fun i => ((hq t i (hd i).1 i (Or.inl rfl) _ (by omega)).2).trans (hcol i)
  have hr := dead_run hO (t + 17)
  have h0 := (hr.colour 0).symm.trans ((hu 0).trans ((hu 1).symm.trans (hr.colour 1)))
  exact absurd (enc_injective h0) (by simp [deadTrace, Tri.at])

/-- The instance of `printed_fails` is admitted. -/
theorem qtmc_printed_fails : CAdmits (lineWorld 3 2) ∧
    ¬ CSolves majorityKind (qtmc printed) (lineWorld 3 2) ∧
    ¬ CSolves majorityKind (qtmc printedProse) (lineWorld 3 2) :=
  ⟨lineWorld_admits 3 2 (by decide), printed_fails (Or.inl rfl), printed_fails (Or.inr rfl)⟩

/-! ## The subtree phase on the election trees: no stale decision of a non-leader -/

/-- The election trees: each particle that is no leader has a father; the children are listed clockwise
from the father. -/
structure Forest (ι : Type) where
  /-- the father; `none` for a leader -/
  par : ι → Option ι
  /-- the children -/
  kids : ι → List ι
  mem : ∀ f q, q ∈ kids f ↔ par q = some f
  /-- the distance to the leader -/
  depth : ι → ℕ
  depth_lt : ∀ f q, par q = some f → depth q = depth f + 1

/-- A configuration of the subtree phase: the colours, and where a leader is expanded to. -/
structure TState (ι : Type) where
  /-- the colours -/
  col : ι → Hue
  /-- the target of an expanded leader -/
  ptr : ι → Option ι

variable {ι : Type} [DecidableEq ι] (F : Forest ι)

/-- The child of `f` that takes part in the current operation. -/
def Forest.turn (s : TState ι) (f : ι) : Option ι :=
  match F.par f with
  | none => s.ptr f
  | some g => turnOf repaired (s.col f) (s.col g).ic (F.kids f) s.col

/-- The new colour that the non-leader `v` decides on the configuration `s`, if any. -/
def Forest.dec (s : TState ι) (v : ι) : Option Hue :=
  match F.par v with
  | none => none
  | some f => if s.col v ≠ .En ∧ F.turn s f = some v then
      coreH repaired (s.col f) (s.col v) (summ ((F.kids v).map s.col)) else none

/-- A step of the subtree phase by the particle `u`.  `free` covers every decision of a leader that is not
expanded toward a child: it may take any leader colour or `cC,c` and expand toward any particle. -/
inductive Forest.Step (s : TState ι) (u : ι) : TState ι → Prop
  | node (a : Hue) (h : F.dec s u = some a) : Step s u ⟨Function.update s.col u a, s.ptr⟩
  | root (q : ι) (a : Hue) (b : Bool) (hr : F.par u = none) (hp : s.ptr u = some q)
      (hq : F.par q = some u) (h : rootH repaired (s.col u) (s.col q) = some (a, b)) :
      Step s u ⟨Function.update s.col u a, if b then Function.update s.ptr u none else s.ptr⟩
  | free (a : Hue) (p : Option ι) (hr : F.par u = none)
      (hp : ∀ q, F.par q = some u → s.ptr u ≠ some q) (ha : a.isEnd = false) :
      Step s u ⟨Function.update s.col u a, Function.update s.ptr u p⟩

/-- The structural invariant of the subtree phase. -/
structure Forest.Inv (s : TState ι) : Prop where
  /-- a non-leader has no leader colour and no colour of another phase -/
  plain : ∀ v f, F.par v = some f → (s.col v).isLead = false
  /-- below an ended particle with value `b` all have ended, with value `b` or none -/
  endV : ∀ v b, s.col v = .E b → ∀ q ∈ F.kids v, s.col q = .E b ∨ s.col q = .En
  /-- below an ended particle without value nobody has a value -/
  endN : ∀ v f, F.par v = some f → s.col v = .En → ∀ q ∈ F.kids v, s.col q = .En
  /-- the father of a `cC` passes, and a leader is expanded toward it -/
  canc : ∀ v f, F.par v = some f → s.col v = .C → (s.col f).isPass = true ∧
    (F.par f = none → s.ptr f = some v)
  /-- a child at work is the first that has not ended -/
  work : ∀ v f g, F.par v = some f → F.par f = some g → (s.col v).isEnd = false →
    (s.col v).isOrd = false → (F.kids f).find? (fun z => !(s.col z).isEnd) = some v

/-! ### Finite checks on colours -/

/-- All colours. -/
def hues : List Hue := (List.finRange 23).map hueOf

theorem mem_hues (h : Hue) : h ∈ hues := by
  rw [← hueOf_enc h]
  exact List.mem_map_of_mem (List.mem_finRange _)

/-- All summaries. -/
def summs : List Summ := .empty :: .ended false false :: .ended false true :: .ended true false ::
  .ended true true :: hues.map .first

theorem mem_summs (s : Summ) : s ∈ summs := by
  cases s with
  | empty => simp [summs]
  | ended a b => cases a <;> cases b <;> simp [summs]
  | first h => simp [summs, mem_hues h]

/-- A father that acts does not change the decision of its child at work. -/
theorem chk_father : ∀ gc ∈ hues, ∀ fc ∈ hues, ∀ vc ∈ hues, vc.isEnd = false →
    ((coreH repaired gc fc (.first vc)).all fun fc' => summs.all fun s =>
      coreH repaired fc vc s == none || coreH repaired fc' vc s == coreH repaired fc vc s) = true := by
  decide +kernel

theorem father_acts {gc fc vc fc' a : Hue} {s : Summ} (h : coreH repaired gc fc (.first vc) = some fc')
    (hv : vc.isEnd = false) (ha : coreH repaired fc vc s = some a) :
    coreH repaired fc' vc s = some a := by
  have := chk_father gc (mem_hues _) fc (mem_hues _) vc (mem_hues _) hv
  rw [h] at this
  simp only [Option.all_some, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at this
  rcases this s (mem_summs s) with h1 | h1
  · rw [h1] at ha; cases ha
  · rw [h1, ha]

/-- The summary of an ended particle with value `b` below which `endV` holds. -/
def Summ.fits (b : Bool) : Summ → Bool
  | .empty => true
  | .ended h0 h1 => if b then !h0 else !h1
  | .first _ => false

/-- An ended particle acts only below a father without a value. -/
theorem chk_ended : ∀ fc ∈ hues, ∀ b, ∀ s ∈ summs, s.fits b = true →
    coreH repaired fc (.E b) s ≠ none → fc.isNull = true ∨ fc.isCanc = true := by decide +kernel

/-- A father without a value all of whose children have ended does not act while one of them has a
value. -/
theorem chk_father_ended : ∀ gc ∈ hues, ∀ fc ∈ hues, fc.isLead = false →
    fc.isNull = true ∨ fc.isCanc = true → ∀ h0 h1, h0 = true ∨ h1 = true →
    coreH repaired gc fc (.ended h0 h1) = none := by decide +kernel

/-- A child that acts does not change the decision of its father. -/
theorem chk_child : ∀ fc ∈ hues, ∀ vc ∈ hues, ∀ qc ∈ hues, qc.isEnd = false →
    coreH repaired fc vc (.first qc) = none ∨ ∀ s ∈ summs, ((coreH repaired vc qc s).all fun qc' =>
      if qc'.isEnd then
        decide (∀ h0 h1, coreH repaired fc vc (.ended h0 h1) = coreH repaired fc vc (.first qc)) &&
        decide (∀ b, coreH repaired fc vc (.first (.c b)) = coreH repaired fc vc (.first qc))
      else coreH repaired fc vc (.first qc') == coreH repaired fc vc (.first qc)) = true := by
  decide +kernel

/-- A leader that acts toward a child does not meet a decision of this child. -/
theorem chk_root : ∀ c ∈ hues, ∀ qc ∈ hues, qc ≠ .En → rootH repaired c qc ≠ none →
    ∀ s ∈ summs, (∀ b, qc = .E b → s.fits b = true) → coreH repaired c qc s = none := by
  decide +kernel

/-- While a child is `cC`, a passing father does nothing. -/
theorem chk_canc : ∀ gc ∈ hues, ∀ fc ∈ hues, fc.isPass = true →
    coreH repaired gc fc (.first .C) = none ∧ rootH repaired fc .C = none := by decide +kernel

/-- A particle becomes `cC` only below a passing father. -/
theorem chk_to_canc : ∀ fc ∈ hues, ∀ vc ∈ hues, ∀ s ∈ summs, coreH repaired fc vc s = some .C →
    fc.isPass = true := by decide +kernel

/-- A non-leader takes no leader colour. -/
theorem chk_plain : ∀ fc ∈ hues, ∀ vc ∈ hues, ∀ s ∈ summs, ∀ a ∈ coreH repaired fc vc s,
    a.isLead = false := by decide +kernel

/-- A particle ends with a value only if all children have ended without the opposite value. -/
theorem chk_endV : ∀ fc ∈ hues, ∀ vc ∈ hues, ∀ s ∈ summs, ∀ b,
    coreH repaired fc vc s = some (.E b) → s.fits b = true := by decide +kernel

/-- A particle ends without a value only if all children have ended without a value. -/
theorem chk_endN : ∀ fc ∈ hues, ∀ vc ∈ hues, ∀ s ∈ summs,
    coreH repaired fc vc s = some .En → s = .empty ∨ s = .ended false false := by decide +kernel

/-- Below an ended father nobody acts, if the invariant holds. -/
theorem chk_below : ∀ b, ∀ s ∈ summs, s.fits b = true →
    coreH repaired (.E b) (.E b) s = none ∧ coreH repaired .En (.E b) s = none := by decide +kernel

/-- A leader takes no ending colour while it operates with a child. -/
theorem chk_root_end : ∀ c ∈ hues, ∀ qc ∈ hues, ∀ x ∈ rootH repaired c qc, x.1.isEnd = false := by
  decide +kernel

/-! ### Summaries -/

section Lists
variable {K : List ι} {h h' : ι → Hue}

omit [DecidableEq ι] in
theorem summ_first {q : ι} (hq : K.find? (fun z => !(h z).isEnd) = some q) :
    summ (K.map h) = .first (h q) := by
  have hne : K.map h ≠ [] := by
    rintro e
    rw [List.map_eq_nil_iff.1 e] at hq; cases hq
  have : (K.map h).find? (fun x => !x.isEnd) = some (h q) := by
    rw [List.find?_map]
    change Option.map h (K.find? fun z => !(h z).isEnd) = _
    rw [hq]; rfl
  rw [summ, ite_eq_right hne, this]

omit [DecidableEq ι] in
theorem all_end (hn : K.find? (fun z => !(h z).isEnd) = none) : ∀ q ∈ K, (h q).isEnd = true := by
  intro q hq
  simpa using List.find?_eq_none.1 hn q hq

omit [DecidableEq ι] in
theorem find_none (hn : ∀ q ∈ K, (h q).isEnd = true) : K.find? (fun z => !(h z).isEnd) = none :=
  List.find?_eq_none.2 fun q hq => by simp [hn q hq]

omit [DecidableEq ι] in
theorem summ_ended (hK : K ≠ []) (hn : K.find? (fun z => !(h z).isEnd) = none) :
    summ (K.map h) = .ended ((K.map h).any (· == .E false)) ((K.map h).any (· == .E true)) := by
  have hne : K.map h ≠ [] := fun e => hK (List.map_eq_nil_iff.1 e)
  have : (K.map h).find? (fun x => !x.isEnd) = none := by
    rw [List.find?_map]
    change Option.map h (K.find? fun z => !(h z).isEnd) = _
    rw [hn]; rfl
  rw [summ, ite_eq_right hne, this]

omit [DecidableEq ι] in
theorem fits_iff (b : Bool) : (summ (K.map h)).fits b = true ↔ ∀ q ∈ K, h q = .E b ∨ h q = .En := by
  by_cases hK : K = []
  · subst hK; simp [summ, Summ.fits]
  cases hf : K.find? (fun z => !(h z).isEnd) with
  | some q =>
    rw [summ_first hf]
    have h1 := List.find?_some hf
    simp only [Summ.fits, Bool.false_eq_true, false_iff]
    intro hall
    rcases hall q (List.mem_of_find?_eq_some hf) with e | e <;> simp [e, Hue.isEnd] at h1
  | none =>
    rw [summ_ended hK hf]
    have he := all_end hf
    have key : ∀ c, (K.map h).any (· == .E c) = false ↔ ∀ q ∈ K, h q ≠ .E c := by
      intro c; simp
    have : ∀ q ∈ K, ∀ b, (h q = .E b ∨ h q = .En) ↔ h q ≠ .E (!b) := by
      intro q hq b
      have := he q hq
      cases hc : h q with
      | E c => cases b <;> cases c <;> simp
      | En => simp
      | _ => rw [hc] at this; simp [Hue.isEnd] at this
    cases b with
    | false =>
      simp only [Summ.fits, Bool.false_eq_true, ite_false, Bool.not_eq_true', key]
      exact forall₂_congr fun q hq => (this q hq false).symm
    | true =>
      simp only [Summ.fits, ite_true, Bool.not_eq_true', key]
      exact forall₂_congr fun q hq => (this q hq true).symm

omit [DecidableEq ι] in
/-- The child at work is the first that has not ended, or all have ended. -/
theorem turnOf_spec {fc : Hue} {gi : Option Bool} {v : ι} (ht : turnOf repaired fc gi K h = some v) :
    v ∈ K ∧ (((h v).isEnd = false ∧ K.find? (fun z => !(h z).isEnd) = some v) ∨
      ((h v).isEnd = true ∧ K.find? (fun z => !(h z).isEnd) = none)) := by
  unfold turnOf at ht
  split at ht
  · next hc =>
    simp only [Bool.and_eq_true, List.all_eq_true] at hc
    have hv := List.mem_of_find?_eq_some ht
    exact ⟨hv, Or.inr ⟨hc.2 v hv, find_none hc.2⟩⟩
  · split at ht
    · next z hz =>
      cases ht
      exact ⟨List.mem_of_find?_eq_some hz, Or.inl ⟨by simpa using List.find?_some hz, hz⟩⟩
    · next hz =>
      have hv := List.mem_of_find?_eq_some ht
      exact ⟨hv, Or.inr ⟨all_end hz v hv, hz⟩⟩

omit [DecidableEq ι] in
theorem turnOf_first {fc : Hue} {gi : Option Bool} {v : ι}
    (hv : K.find? (fun z => !(h z).isEnd) = some v) : turnOf repaired fc gi K h = some v := by
  have h1 := List.find?_some hv
  have h2 := List.mem_of_find?_eq_some hv
  unfold turnOf
  rw [ite_eq_right, hv]
  simp only [Bool.and_eq_true, List.all_eq_true, not_and, not_forall]
  intro _
  exact ⟨v, h2, by simpa using h1⟩

omit [DecidableEq ι] in
theorem find_congr {p p' : ι → Bool} (e : ∀ z ∈ K, p z = p' z) : K.find? p = K.find? p' := by
  induction K with
  | nil => rfl
  | cons a K ih =>
    rw [List.find?_cons, List.find?_cons, e a List.mem_cons_self,
      ih fun z hz => e z (List.mem_cons_of_mem _ hz)]

omit [DecidableEq ι] in
theorem turnOf_congr {fc : Hue} {gi gi' : Option Bool} (e : ∀ z ∈ K, h z = h' z)
    (hg : gi = gi' ∨ fc ≠ .C) : turnOf repaired fc gi K h = turnOf repaired fc gi' K h' := by
  unfold turnOf
  have e1 : (K.all fun z => (h z).isEnd) = K.all fun z => (h' z).isEnd := by
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    exact forall₂_congr fun z hz => by rw [e z hz]
  have e2 : K.find? (fun z => !(h z).isEnd) = K.find? fun z => !(h' z).isEnd :=
    find_congr fun z hz => by rw [e z hz]
  have e3 : K.find? (fun z => !(h z == .En)) = K.find? fun z => !(h' z == .En) :=
    find_congr fun z hz => by rw [e z hz]
  have e4 : K.find? (fun z => opp gi (h z).ic) = K.find? fun z => opp gi (h' z).ic :=
    find_congr fun z hz => by rw [e z hz]
  rw [e1, e2, e3, e4]
  rcases hg with rfl | hg
  · rfl
  · have : (fc == Hue.C) = false := by simpa using hg
    simp [this]

end Lists

/-! ### One step -/

section Steps
variable {F : Forest ι} {s s' : TState ι} {u v f g : ι} {a : Hue}

theorem dec_iff : F.dec s v = some a ↔ ∃ f, F.par v = some f ∧ s.col v ≠ .En ∧ F.turn s f = some v ∧
    coreH repaired (s.col f) (s.col v) (summ ((F.kids v).map s.col)) = some a := by
  unfold Forest.dec
  cases F.par v with
  | none => simp
  | some f =>
    simp only [Option.some.injEq, exists_eq_left']
    split <;> simp_all

theorem Forest.Step.keep (h : F.Step s u s') : ∀ x, x ≠ u → s'.col x = s.col x ∧ s'.ptr x = s.ptr x := by
  intro x hx
  cases h with
  | node a h => exact ⟨Function.update_of_ne hx _ _, rfl⟩
  | root q a b hr hp hq h =>
    refine ⟨Function.update_of_ne hx _ _, ?_⟩
    cases b
    · rfl
    · exact Function.update_of_ne hx _ _
  | free a p hr hp ha => exact ⟨Function.update_of_ne hx _ _, Function.update_of_ne hx _ _⟩

omit [DecidableEq ι] in
theorem ne_father (h : F.par v = some f) : v ≠ f := by
  rintro rfl
  have := F.depth_lt _ _ h
  omega

omit [DecidableEq ι] in
theorem turn_par (hf : F.par f = some g) (h : F.turn s f = some v) : v ∈ F.kids f ∧
    (((s.col v).isEnd = false ∧ (F.kids f).find? (fun z => !(s.col z).isEnd) = some v) ∨
      ((s.col v).isEnd = true ∧ (F.kids f).find? (fun z => !(s.col z).isEnd) = none)) := by
  simp only [Forest.turn, hf] at h
  exact turnOf_spec h

/-- The father of a `cC` does nothing. -/
theorem canc_quiet (hI : F.Inv s) (hf : F.par f = some g) (hc : s.col f = .C) : ¬ F.Step s g s' := by
  obtain ⟨h1, h2⟩ := hI.canc f g hf hc
  intro h
  cases h with
  | node a h =>
    obtain ⟨g', h3, -, -, h4⟩ := dec_iff.1 h
    have := hI.work f g g' hf h3 (by rw [hc]; rfl) (by rw [hc]; rfl)
    rw [summ_first this, hc, (chk_canc _ (mem_hues _) _ (mem_hues _) h1).1] at h4
    cases h4
  | root q a b hr hp hq h =>
    have : q = f := Option.some.inj (hp.symm.trans (h2 hr))
    subst this
    rw [hc, (chk_canc _ (mem_hues .C) _ (mem_hues _) h1).2] at h
    cases h
  | free a p hr hp ha => exact hp f hf (h2 hr)

/-- The child at work changes only through itself, its siblings and its father. -/
theorem turn_keep (hI : F.Inv s) (h : F.Step s u s') (hf : u ≠ f) (hk : u ∉ F.kids f) :
    F.turn s' f = F.turn s f := by
  have hs := h.keep
  unfold Forest.turn
  cases hg : F.par f with
  | none => exact (hs f hf.symm).2
  | some g =>
    simp only
    rw [(hs f hf.symm).1]
    refine turnOf_congr (fun z hz => (hs z ?_).1) ?_
    · rintro rfl; exact hk hz
    · by_cases hc : s.col f = .C
      · left
        have : g ≠ u := by rintro rfl; exact canc_quiet hI hg hc h
        rw [(hs g this).1]
      · exact Or.inr hc

/-- An ended particle with a value that acts, and its father: the father does nothing. -/
theorem ended_acts (hI : F.Inv s) (hv : F.par v = some f) (hf : F.par f = some g)
    (h : F.dec s v = some a) (he : (s.col v).isEnd = true) : F.dec s f = none := by
  obtain ⟨f', h1, h2, h3, h4⟩ := dec_iff.1 h
  obtain rfl : f = f' := Option.some.inj (hv.symm.trans h1)
  obtain ⟨b, hb⟩ : ∃ b, s.col v = .E b := by
    cases hc : s.col v <;> simp_all [Hue.isEnd]
  have hfit := (fits_iff b).2 (hI.endV v b hb)
  rw [hb] at h4
  have hn := chk_ended _ (mem_hues (s.col f)) b _ (mem_summs _) hfit (by rw [h4]; simp)
  obtain ⟨hm, ⟨h5, -⟩ | ⟨-, h5⟩⟩ := turn_par hf h3
  · rw [he] at h5; cases h5
  have hK : F.kids f ≠ [] := List.ne_nil_of_mem hm
  cases hd : F.dec s f with
  | none => rfl
  | some a' =>
    obtain ⟨g', -, -, -, h6⟩ := dec_iff.1 hd
    rw [summ_ended hK h5, chk_father_ended _ (mem_hues _) _ (mem_hues _) (hI.plain f g hf) hn] at h6
    · cases h6
    · have : ∀ b, s.col v = .E b → ((F.kids f).map s.col).any (· == .E b) = true := by
        intro b hb
        simp only [List.any_map, List.any_eq_true]
        exact ⟨v, hm, by simp [hb]⟩
      cases b
      · exact Or.inl (this _ hb)
      · exact Or.inr (this _ hb)

/-- **A decision of a non-leader stays the current one** when another particle acts. -/
theorem persist (hI : F.Inv s) (hv : F.dec s v = some a) (h : F.Step s u s') (huv : u ≠ v) :
    F.dec s' v = some a := by
  have hs := h.keep
  obtain ⟨f, h1, h2, h3, h4⟩ := dec_iff.1 hv
  have hvk : v ∈ F.kids f := (F.mem f v).2 h1
  have hdv := F.depth_lt _ _ h1
  have hcv : s'.col v = s.col v := (hs v huv.symm).1
  refine dec_iff.2 ⟨f, h1, by rw [hcv]; exact h2, ?_⟩
  rw [hcv]
  by_cases huf : u = f
  · -- the father acts
    subst huf
    have hkv : (F.kids v).map s'.col = (F.kids v).map s.col := by
      refine List.map_congr_left fun z hz => (hs z ?_).1
      rintro rfl
      have := F.depth_lt _ _ ((F.mem v z).1 hz)
      omega
    have hkf : ∀ z ∈ F.kids u, s'.col z = s.col z := by
      intro z hz
      exact (hs z (ne_father ((F.mem u z).1 hz))).1
    rw [hkv]
    cases h with
    | node a' h =>
      obtain ⟨g, h5, -, -, h6⟩ := dec_iff.1 h
      obtain ⟨-, ⟨h7, h8⟩ | ⟨h7, -⟩⟩ := turn_par h5 h3
      · rw [summ_first h8] at h6
        have h9 : (F.kids u).find? (fun z => !((Function.update s.col u a') z).isEnd) = some v := by
          rw [← h8]
          exact find_congr fun z hz => by rw [show Function.update s.col u a' z = s.col z from hkf z hz]
        refine ⟨?_, ?_⟩
        · simp only [Forest.turn, h5]
          exact turnOf_first h9
        · simp only [Function.update_self]
          exact father_acts h6 h7 h4
      · rw [ended_acts hI h1 h5 hv h7] at h
        cases h
    | root q a' b hr hp hq h =>
      exfalso
      simp only [Forest.turn, hr] at h3
      obtain rfl : q = v := Option.some.inj (hp.symm.trans h3)
      rw [chk_root _ (mem_hues (s.col u)) _ (mem_hues _) h2 (by rw [h]; simp) _ (mem_summs _)
        fun b hb => (fits_iff b).2 (hI.endV q b hb)] at h4
      cases h4
    | free a' p hr hp ha =>
      exfalso
      simp only [Forest.turn, hr] at h3
      exact hp v h1 h3
  · have hcf : s'.col f = s.col f := (hs f (Ne.symm huf)).1
    rw [hcf]
    by_cases huk : u ∈ F.kids f
    · -- a sibling cannot act
      exfalso
      have hpu := (F.mem f u).1 huk
      cases h with
      | node a' h =>
        obtain ⟨f', h5, -, h6, -⟩ := dec_iff.1 h
        obtain rfl : f = f' := Option.some.inj (hpu.symm.trans h5)
        exact huv (Option.some.inj (h6.symm.trans h3))
      | root q a' b hr hp hq h => rw [hr] at hpu; cases hpu
      | free a' p hr hp ha => rw [hr] at hpu; cases hpu
    refine ⟨(turn_keep hI h huf huk).trans h3, ?_⟩
    by_cases hukv : u ∈ F.kids v
    · -- a child acts
      have hpu := (F.mem v u).1 hukv
      cases h with
      | root q a' b hr hp hq h => rw [hr] at hpu; cases hpu
      | free a' p hr hp ha => rw [hr] at hpu; cases hpu
      | node a' h =>
        obtain ⟨v', h5, h6, h7, h8⟩ := dec_iff.1 h
        obtain rfl : v = v' := Option.some.inj (hpu.symm.trans h5)
        obtain ⟨-, ⟨h9, h10⟩ | ⟨h9, -⟩⟩ := turn_par h1 h7
        · have hc := chk_child _ (mem_hues (s.col f)) _ (mem_hues (s.col v)) _ (mem_hues (s.col u)) h9
          rw [summ_first h10] at h4
          rcases hc with hc | hc
          · rw [hc] at h4; cases h4
          have hc := hc _ (mem_summs (summ ((F.kids u).map s.col)))
          rw [h8, Option.all_some] at hc
          have hother : ∀ z, z ≠ u → Function.update s.col u a' z = s.col z :=
            fun z hz => Function.update_of_ne hz _ _
          by_cases he : a'.isEnd = true
          · rw [ite_eq_left he, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hc
            cases hn : (F.kids v).find? (fun z => !((Function.update s.col u a') z).isEnd) with
            | none =>
              change coreH repaired _ _ (summ ((F.kids v).map (Function.update s.col u a'))) = _
              rw [summ_ended (List.ne_nil_of_mem hukv) hn, hc.1, h4]
            | some z =>
              change coreH repaired _ _ (summ ((F.kids v).map (Function.update s.col u a'))) = _
              have hz := List.find?_some hn
              have hzk := List.mem_of_find?_eq_some hn
              have hzu : z ≠ u := by
                rintro rfl
                simp [he] at hz
              rw [summ_first hn, hother z hzu]
              rw [hother z hzu] at hz
              have hz' : (s.col z).isEnd = false := by simpa using hz
              cases ho : (s.col z).isOrd with
              | false =>
                have := hI.work z v f ((F.mem v z).1 hzk) h1 hz' ho
                exact absurd (Option.some.inj (this.symm.trans h10)) hzu
              | true =>
                obtain ⟨b, hb⟩ : ∃ b, s.col z = .c b := by
                  cases hc : s.col z <;> simp_all [Hue.isOrd]
                rw [hb, hc.2, h4]
          · rw [ite_eq_right he, beq_iff_eq] at hc
            have hn : (F.kids v).find? (fun z => !((Function.update s.col u a') z).isEnd) = some u := by
              rw [← h10]
              refine find_congr fun z _ => ?_
              by_cases hz : z = u
              · subst hz
                simp [h9, he]
              · rw [hother z hz]
            change coreH repaired _ _ (summ ((F.kids v).map (Function.update s.col u a'))) = _
            rw [summ_first hn, Function.update_self, hc, h4]
        · rw [ended_acts hI hpu h1 h h9] at hv
          cases hv
    · have : (F.kids v).map s'.col = (F.kids v).map s.col := by
        refine List.map_congr_left fun z hz => (hs z ?_).1
        rintro rfl; exact hukv hz
      rw [this, h4]

/-- **The invariant is preserved.** -/
theorem Forest.Inv.step (hI : F.Inv s) (h : F.Step s u s') : F.Inv s' := by
  have hs := h.keep
  have hself : ∀ w, F.par u = some w → ∃ a, F.dec s u = some a ∧ s'.col u = a := by
    intro w hw
    cases h with
    | node a h => exact ⟨a, h, Function.update_self _ _ _⟩
    | root q a b hr hp hq h => rw [hr] at hw; cases hw
    | free a p hr hp ha => rw [hr] at hw; cases hw
  have hrootEnd : F.par u = none → (s'.col u).isEnd = false := by
    intro hu
    cases h with
    | node a h =>
      obtain ⟨f, h1, -⟩ := dec_iff.1 h
      rw [hu] at h1; cases h1
    | root q a b hr hp hq h =>
      simp only [Function.update_self]
      exact chk_root_end _ (mem_hues (s.col u)) _ (mem_hues (s.col q)) _ h
    | free a p hr hp ha => simp only [Function.update_self]; exact ha
  have hkids : ∀ v, v = u → ∀ q ∈ F.kids v, s'.col q = s.col q := by
    rintro v rfl q hq
    exact (hs q (ne_father ((F.mem v q).1 hq))).1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro v f hv
    by_cases hvu : v = u
    · subst hvu
      obtain ⟨a, h1, h2⟩ := hself f hv
      obtain ⟨f', -, -, -, h3⟩ := dec_iff.1 h1
      rw [h2]
      exact chk_plain _ (mem_hues _) _ (mem_hues _) _ (mem_summs _) a h3
    · rw [(hs v hvu).1]; exact hI.plain v f hv
  · intro v b hb q hq
    by_cases hvu : v = u
    · rw [hkids v hvu q hq]
      subst hvu
      cases hv : F.par v with
      | none =>
        have := hrootEnd hv
        rw [hb] at this; cases this
      | some f =>
        obtain ⟨a, h1, h2⟩ := hself f hv
        obtain ⟨f', -, -, -, h3⟩ := dec_iff.1 h1
        rw [← h2, hb] at h3
        exact (fits_iff b).1 (chk_endV _ (mem_hues _) _ (mem_hues _) _ (mem_summs _) b h3) q hq
    · rw [(hs v hvu).1] at hb
      by_cases hqu : q = u
      · exfalso
        subst hqu
        obtain ⟨a, h1, -⟩ := hself v ((F.mem v q).1 hq)
        obtain ⟨f', h4, h5, -, h3⟩ := dec_iff.1 h1
        obtain rfl : v = f' := Option.some.inj (((F.mem v q).1 hq).symm.trans h4)
        have h6 := (hI.endV v b hb q hq).resolve_right h5
        rw [hb, h6, (chk_below b _ (mem_summs _) ((fits_iff b).2 (hI.endV q b h6))).1] at h3
        cases h3
      · rw [(hs q hqu).1]; exact hI.endV v b hb q hq
  · intro v f hv hn q hq
    by_cases hvu : v = u
    · rw [hkids v hvu q hq]
      subst hvu
      obtain ⟨a, h1, h2⟩ := hself f hv
      obtain ⟨f', -, -, -, h3⟩ := dec_iff.1 h1
      rw [← h2, hn] at h3
      have h4 := chk_endN _ (mem_hues _) _ (mem_hues _) _ (mem_summs _) h3
      have h5 : ∀ b, (summ ((F.kids v).map s.col)).fits b = true := by
        intro b
        rcases h4 with h4 | h4 <;> rw [h4] <;> cases b <;> rfl
      rcases (fits_iff false).1 (h5 false) q hq with h6 | h6
      · rcases (fits_iff true).1 (h5 true) q hq with h7 | h7
        · rw [h6] at h7; cases h7
        · exact h7
      · exact h6
    · rw [(hs v hvu).1] at hn
      by_cases hqu : q = u
      · exfalso
        subst hqu
        obtain ⟨a, h1, -⟩ := hself v ((F.mem v q).1 hq)
        obtain ⟨f', -, h5, -⟩ := dec_iff.1 h1
        exact h5 (hI.endN v f hv hn q hq)
      · rw [(hs q hqu).1]; exact hI.endN v f hv hn q hq
  · intro v f hv hc
    by_cases hvu : v = u
    · subst hvu
      obtain ⟨a, h1, h2⟩ := hself f hv
      obtain ⟨f', h4, -, h5, h3⟩ := dec_iff.1 h1
      obtain rfl : f = f' := Option.some.inj (hv.symm.trans h4)
      have hfu := (ne_father hv).symm
      rw [← h2, hc] at h3
      rw [(hs f hfu).1, (hs f hfu).2]
      refine ⟨chk_to_canc _ (mem_hues _) _ (mem_hues _) _ (mem_summs _) h3, fun hf => ?_⟩
      simpa only [Forest.turn, hf] using h5
    · rw [(hs v hvu).1] at hc
      have hfu : f ≠ u := by
        rintro rfl
        exact canc_quiet hI hv hc h
      rw [(hs f hfu).1, (hs f hfu).2]
      exact hI.canc v f hv hc
  · intro v f g hv hf he ho
    by_cases hfu : f = u
    · rw [find_congr (p' := fun z => !(s.col z).isEnd) fun z hz => by rw [hkids f hfu z hz]]
      rw [hkids f hfu v ((F.mem f v).2 hv)] at he ho
      exact hI.work v f g hv hf he ho
    by_cases huk : u ∈ F.kids f
    · have hpu := (F.mem f u).1 huk
      obtain ⟨a, h1, h2⟩ := hself f hpu
      obtain ⟨f', h4, -, h5, -⟩ := dec_iff.1 h1
      obtain rfl : f = f' := Option.some.inj (hpu.symm.trans h4)
      obtain ⟨-, h6⟩ := turn_par hf h5
      by_cases hvu : v = u
      · subst hvu
        rcases h6 with ⟨h6, h7⟩ | ⟨-, h7⟩
        · rw [← h7]
          refine find_congr fun z _ => ?_
          by_cases hz : z = v
          · subst hz; rw [he, h6]
          · rw [(hs z hz).1]
        · refine (find_uniq ?_).2 ⟨huk, by simp [he]⟩
          have : ∀ z ∈ F.kids f, (!(s'.col z).isEnd) = true → z = v := by
            intro z hz h8
            by_contra hzv
            rw [(hs z hzv).1, all_end h7 z hz] at h8
            cases h8
          intro x hx y hy h8 h9
          exact (this x hx h8).trans (this y hy h9).symm
      · exfalso
        rw [(hs v hvu).1] at he ho
        have h8 := hI.work v f g hv hf he ho
        rcases h6 with ⟨-, h7⟩ | ⟨-, h7⟩
        · exact hvu (Option.some.inj (h8.symm.trans h7))
        · rw [h8] at h7; cases h7
    · have hk : ∀ z ∈ F.kids f, s'.col z = s.col z := by
        intro z hz
        refine (hs z ?_).1
        rintro rfl; exact huk hz
      rw [find_congr (p' := fun z => !(s.col z).isEnd) fun z hz => by rw [hk z hz]]
      rw [hk v ((F.mem f v).2 hv)] at he ho
      exact hI.work v f g hv hf he ho

/-! ### Look and Move separate -/

/-- What a particle decides in the subtree phase: its new colour, and whether it contracts back.  A leader
that is not expanded toward a child is not covered (`Forest.AStep.free`). -/
def Forest.now (F : Forest ι) (s : TState ι) (v : ι) : Option (Hue × Bool) :=
  match F.par v with
  | some _ => (F.dec s v).map fun a => (a, false)
  | none => match s.ptr v with
    | some q => if F.par q = some v then rootH repaired (s.col v) (s.col q) else none
    | none => none

/-- A decision is carried out. -/
def TState.exec (s : TState ι) (v : ι) (x : Hue × Bool) : TState ι :=
  ⟨Function.update s.col v x.1, if x.2 then Function.update s.ptr v none else s.ptr⟩

/-- One event of the weak scheduler: a Look, a Move that carries out the decision of an earlier Look, or a
Move of a leader that is not expanded toward a child, with an arbitrary, possibly stale decision. -/
inductive Forest.AStep (F : Forest ι) (s : TState ι) (p : ι → Option (Hue × Bool)) :
    TState ι → (ι → Option (Hue × Bool)) → Prop
  | look (v : ι) (h : p v = none) : AStep F s p s (Function.update p v (F.now s v))
  | move (v : ι) (x : Hue × Bool) (h : p v = some x) : AStep F s p (s.exec v x) (Function.update p v none)
  | free (u : ι) (a : Hue) (q : Option ι) (hr : F.par u = none)
      (hp : ∀ q, F.par q = some u → s.ptr u ≠ some q) (ha : a.isEnd = false) :
      AStep F s p ⟨Function.update s.col u a, Function.update s.ptr u q⟩ p

theorem now_step {x : Hue × Bool} (h : F.now s v = some x) : F.Step s v (s.exec v x) := by
  unfold Forest.now at h
  cases hv : F.par v with
  | some f =>
    simp only [hv, Option.map_eq_some_iff] at h
    obtain ⟨a, h1, rfl⟩ := h
    exact .node a h1
  | none =>
    cases hq : s.ptr v with
    | none => simp [hv, hq] at h
    | some q =>
      simp only [hv, hq] at h
      split at h
      · next hpq => exact .root q x.1 x.2 hv hq hpq h
      · cases h

theorem now_persist (hI : F.Inv s) {x : Hue × Bool} (hv : F.now s v = some x) (h : F.Step s u s')
    (huv : u ≠ v) : F.now s' v = some x := by
  unfold Forest.now at hv ⊢
  cases hf : F.par v with
  | some f =>
    simp only [hf, Option.map_eq_some_iff] at hv ⊢
    obtain ⟨a, h1, rfl⟩ := hv
    exact ⟨a, persist hI h1 h huv, rfl⟩
  | none =>
    have hs := h.keep v huv.symm
    cases hq : s.ptr v with
    | none => simp [hf, hq] at hv
    | some q =>
      simp only [hf, hq, hs.2, hs.1] at hv ⊢
      split at hv
      · next hpq =>
        rw [ite_eq_left hpq]
        have hqu : q ≠ u := by
          rintro rfl
          cases h with
          | node a h =>
            obtain ⟨f', h1, h2, -, h4⟩ := dec_iff.1 h
            obtain rfl : v = f' := Option.some.inj (hpq.symm.trans h1)
            rw [chk_root _ (mem_hues (s.col v)) _ (mem_hues _) h2 (by rw [hv]; simp) _ (mem_summs _)
              fun b hb => (fits_iff b).2 (hI.endV q b hb)] at h4
            cases h4
          | root q' a b hr hp hq h => rw [hr] at hpq; cases hpq
          | free a p hr hp ha => rw [hr] at hpq; cases hpq
        rw [(h.keep q hqu).1]
        exact hv
      · cases hv

/-- **No stale decision in the subtree phase** (P3 of the contract).  Look and Move are separate.  In every
run that starts from the invariant without pending decisions, every pending decision of a non-leader, and of
a leader expanded toward a child, is at each time the decision it would take on the present configuration;
and the invariant holds.  Only leaders not expanded toward a child may move on an old view. -/
theorem no_stale {S : ℕ → TState ι} {P : ℕ → ι → Option (Hue × Bool)} (h0 : F.Inv (S 0))
    (hP : ∀ v, P 0 v = none) (hstep : ∀ t, F.AStep (S t) (P t) (S (t + 1)) (P (t + 1))) :
    ∀ t, F.Inv (S t) ∧ ∀ v x, P t v = some x → F.now (S t) v = some x := by
  intro t
  induction t with
  | zero => exact ⟨h0, fun v x h => by rw [hP] at h; cases h⟩
  | succ t ih =>
    obtain ⟨hI, hN⟩ := ih
    have := hstep t
    generalize S (t + 1) = s1, P (t + 1) = p1 at this
    cases this with
    | look v h =>
      refine ⟨hI, fun w x hw => ?_⟩
      by_cases hwv : w = v
      · subst hwv; rw [Function.update_self] at hw; exact hw
      · rw [Function.update_of_ne hwv] at hw; exact hN w x hw
    | move v x h =>
      have hst := now_step (hN v x h)
      refine ⟨hI.step hst, fun w y hw => ?_⟩
      by_cases hwv : w = v
      · subst hwv; rw [Function.update_self] at hw; cases hw
      · rw [Function.update_of_ne hwv] at hw
        exact now_persist hI (hN w y hw) hst (Ne.symm hwv)
    | free u a q hr hp ha =>
      have hst : F.Step (S t) u ⟨Function.update (S t).col u a, Function.update (S t).ptr u q⟩ :=
        .free a q hr hp ha
      refine ⟨hI.step hst, fun w y hw => ?_⟩
      by_cases hwu : w = u
      · subst hwu
        exfalso
        have h1 := hN w y hw
        unfold Forest.now at h1
        cases hq : (S t).ptr w with
        | none => simp [hr, hq] at h1
        | some q' =>
          simp only [hr, hq] at h1
          split at h1
          · next h2 => exact hp q' h2 hq
          · cases h1
      · exact now_persist hI (hN w y hw) hst (Ne.symm hwu)

omit [DecidableEq ι] in
/-- The invariant holds when the subtree phase starts: the non-leaders have their initial colours. -/
theorem Forest.Inv.start (h : ∀ v f, F.par v = some f → (s.col v).isOrd = true)
    (hr : ∀ v, F.par v = none → (s.col v).isLead = true) : F.Inv s := by
  have key : ∀ v f, F.par v = some f → ∃ b, s.col v = .c b := by
    intro v f hv
    have := h v f hv
    cases hc : s.col v <;> simp_all [Hue.isOrd]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro v f hv
    obtain ⟨b, hb⟩ := key v f hv
    rw [hb]; rfl
  · intro v b hb
    cases hv : F.par v with
    | none =>
      have := hr v hv
      rw [hb] at this; cases this
    | some f =>
      obtain ⟨b', hb'⟩ := key v f hv
      rw [hb] at hb'; cases hb'
  · intro v f hv hb
    obtain ⟨b', hb'⟩ := key v f hv
    rw [hb] at hb'; cases hb'
  · intro v f hv hb
    obtain ⟨b', hb'⟩ := key v f hv
    rw [hb] at hb'; cases hb'
  · intro v f g hv _ _ ho
    rw [h v f hv] at ho; cases ho

end Steps

end MobilityMatters.Survey.ConsensusAmoebots.Qtmc
