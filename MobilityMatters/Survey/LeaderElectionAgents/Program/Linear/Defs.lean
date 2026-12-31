module

public import MobilityMatters.Techniques.LinearDispersion.SyncLinearDesign
public import MobilityMatters.Techniques.LinearDispersion.IDDFSCodeFacts
public import MobilityMatters.Survey.LeaderElectionAgents.Program.Linear.Color

@[expose] public section

/-!
# The election program of hub task 445: record, clock, rule and code

A rule for `k = n` agents that elects the agent with the largest label in `O(n)` rounds with
`O(log n)` bits, for the rows `obligation_Chand2026MDS_no_knowledge_2` and
`obligation_Kshemkalyani2025NearLinear_no_knowledge_1`.  **Our own algorithm, not the printed one of
either source.**  This file only defines it and proves that the code of a record can be read back.

A step has 8 rounds.  Round `0`: one round of `slRule` (`SyncLinearDesign.core`), at home.  Rounds
`1` to `3`: the way out, by at most 3 ports.  Round `4`: look and compute.  Rounds `5` to `7`: the way
back.  Steps are grouped in blocks `j = 0, 1, …` with `M = 2 ^ j`:

* *idle*, `13504 M` steps: the dispersion ends in the first block with `n ≤ M`;
* *wake*, `4 M` steps: an awake agent polls its ports in turn; an agent that sleeps is at home, and
  whoever meets an awake agent takes over its clock;
* *init*, one step: the colour is the label;
* *setup*, `F = 2 j + 4` iterations.  All agents go to `f x`, the neighbour at port `0`, and see those
  with the same `f`; the helper `h x` is the next smaller label there (cyclically), or the agent of
  `f x` if `x` is alone.  Then a sweep over the `F` bits of the labels, in which lone agents meet the
  agent of `f x`.  Then one colour step (`cv`);
* *flood*, `3 M + 1` slots of 8 colours and 5 jobs: poll the own node; poll the node of the sibling
  whose helper one is; the same for the lone visitor; tell both what was heard.

Agents that meet share the largest label heard, `mx`.  At the end of block `j` an agent goes on if
`2 ^ (j + 1) ≤ 4 (mx + 1)`, and falls asleep otherwise.  The agent with the largest label `Mx ≥ n - 1`
is awake up to the first block with `n ≤ M`, and `mx ≤ Mx` bounds the clock for ever.

| source | Lean name | status |
|---|---|---|
| own algorithm (hub task 445): record of an agent | `St` | DEFINED |
| clock of a block | `Phase`, `phase`, `blockLen` | DEFINED |
| ports of the excursion of a step | `plan` | DEFINED |
| look and compute | `lookStep` | DEFINED |
| the rule | `rule` | DEFINED |
| the record as one number, and back | `enc`, `dec`, `dec_enc` | PROVED |
| [Chand2026MDS] Remark 4.5 p. 10, [Kshemkalyani2025NearLinear] Thm 1.1 | (none) | NOT PROVED here |
-/

namespace MobilityMatters.Survey.LeaderElectionAgents.Linear

open MobilityMatters.Survey.Dispersion.SyncLinearDesign (core encode unkey n2b n2b_b2n)
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule (encT decT decT_encT b2n)
open MobilityMatters.Survey.Dispersion.IDDFSCode (lEnc lDec lDec_lEnc)

/-- **The record of an agent.**  `dr` register of `slRule`; `stop`, `j`, `T`, `r` clock (asleep,
block, step of the block, round of the step); `path`, `back` ports still to take out and back; `hd`
degree of the home; `mx` largest label heard; `lead` the flag; `c`, `got` own colour and colour of the
helper; `lone` nobody else has the same `f`; `sibP`, `sibD` and `lvP`, `lvD` the two nodes to help,
each as a port and a degree (degree `0`: none). -/
structure St where
  dr : ℕ := encode { fresh := true }
  stop : Bool := false
  j : ℕ := 0
  T : ℕ := 0
  r : ℕ := 0
  path : List ℕ := []
  back : List ℕ := []
  hd : ℕ := 0
  mx : ℕ := 0
  lead : Bool := false
  c : ℕ := 0
  got : ℕ := 0
  lone : Bool := false
  sibP : ℕ := 0
  sibD : ℕ := 0
  lvP : ℕ := 0
  lvD : ℕ := 0

/-! ## The clock of a block -/

/-- Number of label bits read in block `j`, and number of colour steps. -/
def bitsOf (j : ℕ) : ℕ := 2 * j + 4
/-- Steps of the idle part. -/
def idleLen (j : ℕ) : ℕ := 13504 * 2 ^ j
/-- Steps of the wake part. -/
def wakeLen (j : ℕ) : ℕ := 4 * 2 ^ j
/-- Steps of one setup iteration. -/
def iterLen (j : ℕ) : ℕ := 2 * bitsOf j + 2
/-- Steps of the setup. -/
def setupLen (j : ℕ) : ℕ := bitsOf j * iterLen j
/-- Steps of the flood. -/
def floodLen (j : ℕ) : ℕ := (3 * 2 ^ j + 1) * 40
/-- The first step of the setup. -/
def setupAt (j : ℕ) : ℕ := idleLen j + wakeLen j + 1
/-- Steps of block `j`. -/
def blockLen (j : ℕ) : ℕ := setupAt j + setupLen j + floodLen j

/-- What a step of a block is for. -/
inductive Phase
  | idle
  | wake (s : ℕ)
  | init
  | all
  | sweep (i : ℕ) (b : Bool)
  | upd
  | flood (s col job : ℕ)
  deriving DecidableEq

/-- The phase of step `q` of a setup iteration with `F` bits. -/
def iterPhase (F q : ℕ) : Phase :=
  if q = 0 then .all
  else if q ≤ 2 * F then .sweep ((q - 1) / 2) (decide ((q - 1) % 2 = 1))
  else .upd

/-- The phase of step `T` of block `j`. -/
def phase (j T : ℕ) : Phase :=
  if T < idleLen j then .idle
  else if T < idleLen j + wakeLen j then .wake (T - idleLen j)
  else if T < setupAt j then .init
  else if T < setupAt j + setupLen j then iterPhase (bitsOf j) ((T - setupAt j) % iterLen j)
  else
    let a := T - (setupAt j + setupLen j)
    .flood (a / 40) (a % 40 / 5) (a % 5)

/-! ## The excursion of a step -/

/-- The ports of the five jobs of a flood slot `s`. -/
def jobPlan (o : St) (s : ℕ) : ℕ → List ℕ
  | 0 => [s % o.hd]
  | 1 => if o.sibD = 0 then [] else [0, o.sibP, s % o.sibD]
  | 2 => if o.lvD = 0 then [] else [o.lvP, s % o.lvD]
  | 3 => if o.sibD = 0 then [] else [0, o.sibP]
  | _ => if o.lvD = 0 then [] else [o.lvP]

/-- **The ports of the excursion** of the agent with label `lab`, from its record. -/
def plan (lab : ℕ) (o : St) : List ℕ :=
  if o.stop then []
  else match phase o.j o.T with
    | .wake s => [s % o.hd]
    | .all => [0]
    | .sweep i b => if o.lone = true ∧ lab.testBit i = b then [0] else []
    | .flood s col job => if o.c = col then jobPlan o s job else []
    | _ => []

/-! ## Look and compute -/

/-- The largest value of `g` over the agents of `co`. -/
def top (co : Multiset (ℕ × St)) (g : ℕ × St → ℕ) : ℕ := (co.map g).sup

/-- The next smaller label than `l` in `g`, cyclically. -/
def predL (g : Multiset ℕ) (l : ℕ) : ℕ :=
  if (g.filter (· < l)).card = 0 then g.sup else (g.filter (· < l)).sup

/-- The step in which everybody is at `f`: the helper is the next smaller label (cyclically), and one
helps the agent whose next smaller label one has. -/
def allStep (lab : ℕ) (o : St) (co : Multiset (ℕ × St)) : St :=
  if co.card = 0 then { o with lone := true, sibP := 0, sibD := 0, lvP := 0, lvD := 0 }
  else
    let g := lab ::ₘ co.map Prod.fst
    let cl := co.filter fun x => predL g x.1 = lab
    { o with
      lone := false
      got := top (co.filter fun x => x.1 = predL g lab) (·.2.c)
      sibP := top cl (·.2.back.headD 0)
      sibD := top cl (·.2.hd)
      lvP := 0
      lvD := 0 }

/-- One step of the sweep: a visitor reads the colour, the agent at home notes the visitor. -/
def sweepStep (o : St) (co : Multiset (ℕ × St)) : St :=
  if co.card = 0 then o
  else if o.back = [] then { o with lvP := top co (·.2.back.headD 0), lvD := top co (·.2.hd) }
  else { o with got := top co (·.2.c) }

/-- One tick of the clock; at the end of a block an agent with `4 (mx + 1) < 2 ^ (j + 1)` falls
asleep. -/
def tick (o : St) : St :=
  if o.T + 1 < blockLen o.j then { o with T := o.T + 1 }
  else if 2 ^ (o.j + 1) ≤ 4 * (o.mx + 1) then { o with j := o.j + 1, T := 0 }
  else { o with stop := true }

/-- What an awake agent computes in the phase of its clock. -/
def act (lab : ℕ) (o : St) (co : Multiset (ℕ × St)) : St :=
  match phase o.j o.T with
  | .init => { o with c := lab }
  | .all => allStep lab o co
  | .sweep _ _ => sweepStep o co
  | .upd => { o with c := cv (bitsOf o.j) o.c o.got }
  | _ => o

/-- The largest label heard, after a look. -/
def newMx (lab : ℕ) (o : St) (co : Multiset (ℕ × St)) : ℕ := max (max o.mx lab) (top co (·.2.mx))

/-- The awake agents of `co`. -/
def awake (co : Multiset (ℕ × St)) : Multiset (ℕ × St) := co.filter fun x => x.2.stop = false

/-- **Look and compute**, in round `4` of a step. -/
def lookStep (lab : ℕ) (o : St) (co : Multiset (ℕ × St)) : St :=
  let a := { o with mx := newMx lab o co, lead := decide (newMx lab o co = lab) }
  if o.stop then
    if (awake co).card = 0 then a
    else tick { a with stop := false, j := top (awake co) (·.2.j), T := top (awake co) (·.2.T) }
  else tick (act lab a co)

/-! ## The rule -/

/-- One round of the way out. -/
def outStep (deg : ℕ) (rv : ℕ → ℕ) (o : St) : St × Option ℕ :=
  match o.path with
  | [] => (o, none)
  | p :: ps =>
    if p < deg then ({ o with path := ps, back := rv p :: o.back }, some p)
    else ({ o with path := [] }, none)

/-- One round of the way back. -/
def backStep (o : St) : St × Option ℕ :=
  match o.back with
  | [] => (o, none)
  | p :: ps => ({ o with back := ps }, some p)

/-- The outcome of one round of `slRule` for the label `lab` and the register `x`, from the labels and
registers `co` of the others.  Reverse ports are read below the degree only. -/
def dispOut (deg : ℕ) (rv : ℕ → ℕ) (lab x : ℕ) (co : Multiset (ℕ × ℕ)) :
    MobilityMatters.Survey.Dispersion.SyncLinearDesign.Out :=
  core deg (fun q => if q < deg then rv q else 0) (unkey (Nat.pair lab x))
    (((co.map fun y => Nat.pair y.1 y.2).sort (· ≤ ·)).map unkey)

/-- One round of `slRule`, at home. -/
def dispStep (deg : ℕ) (rv : ℕ → ℕ) (lab : ℕ) (o : St) (co : Multiset (ℕ × St)) : St × Option ℕ :=
  let x := dispOut deg rv lab o.dr (co.map fun y => (y.1, y.2.dr))
  ({ o with dr := encode x.1 }, x.2)

/-- The record with which an agent sets out. -/
def setOut (deg lab : ℕ) (o : St) : St :=
  { o with hd := deg, back := [], path := plan lab { o with hd := deg } }

/-- What an agent does in round `o.r` of a step. -/
def body (deg : ℕ) (rv : ℕ → ℕ) (lab : ℕ) (o : St) (co : Multiset (ℕ × St)) : St × Option ℕ :=
  if o.r = 0 then dispStep deg rv lab o co
  else if o.r = 1 then outStep deg rv (setOut deg lab o)
  else if o.r ≤ 3 then outStep deg rv o
  else if o.r = 4 then (lookStep lab o co, none)
  else backStep o

/-- **The rule**: from the degree and the reverse ports of the node, the own label and record and the
labelled records of the co-located agents, the new record and the port to leave by. -/
def rule (deg : ℕ) (rv : ℕ → ℕ) (me : ℕ × St) (co : Multiset (ℕ × St)) : St × Option ℕ :=
  let y := body deg rv me.1 me.2 co
  ({ y.1 with r := (me.2.r + 1) % 8 }, y.2)

/-! ## The record as one number -/

/-- The fields of a record. -/
def flds (o : St) : List ℕ :=
  [o.dr, b2n o.stop, o.j, o.T, o.r, lEnc o.path, lEnc o.back, o.hd, o.mx, b2n o.lead, o.c, o.got,
    b2n o.lone, o.sibP, o.sibD, o.lvP, o.lvD]

/-- The record as one number. -/
def enc (o : St) : ℕ := encT 5 (flds o ++ List.replicate 15 0)

/-- The record with the given fields. -/
def ofFlds (l : List ℕ) : St where
  dr := l.getD 0 0
  stop := n2b (l.getD 1 0)
  j := l.getD 2 0
  T := l.getD 3 0
  r := l.getD 4 0
  path := lDec (l.getD 5 0)
  back := lDec (l.getD 6 0)
  hd := l.getD 7 0
  mx := l.getD 8 0
  lead := n2b (l.getD 9 0)
  c := l.getD 10 0
  got := l.getD 11 0
  lone := n2b (l.getD 12 0)
  sibP := l.getD 13 0
  sibD := l.getD 14 0
  lvP := l.getD 15 0
  lvD := l.getD 16 0

/-- The record of a number. -/
def dec (x : ℕ) : St := ofFlds (decT 5 x)

/-- **The code can be read back.** -/
theorem dec_enc (o : St) : dec (enc o) = o := by
  rw [dec, enc, decT_encT 5 _ (by simp [flds])]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := o
  simp only [ofFlds, flds, List.cons_append, List.getD_cons_zero, List.getD_cons_succ, n2b_b2n,
    lDec_lEnc]

end MobilityMatters.Survey.LeaderElectionAgents.Linear
