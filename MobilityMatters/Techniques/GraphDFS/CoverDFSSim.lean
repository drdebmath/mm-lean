module

public import MobilityMatters.Techniques.GraphDFS.CoverDFS
public import MobilityMatters.Techniques.GraphDFS.CoverDFSInv

@[expose] public section

/-!
# The covering DFS: four engine rounds are one cycle (6 Nov 2026)

`CRun` is a synchronous run of the rule `CoverDFS.rule` from the rooted start: the position and
the record of every agent in every round, each round given by the rule applied to the agent's
view (`obs`: the keys and records of the co-located agents).  The engine runs of the generated
models are such runs (`CoverDFSRows.lean`).

The configuration of round `4 j + r` is an explicit function of the abstract state
`run C j` (`posR`, `recR`): in the round `≡ 0` the settled agents are home and the free agents
on the head; in the rounds `≡ 1, 2` the probers stand on the probed neighbours; in the round
`≡ 2` the coverers that have not stopped stand on their covered children; in the round `≡ 3`
everybody is back.  `CRun.sim` proves it, given the structural invariant of every abstract
state (proved in `CoverDFSScan.lean` / `CoverDFSTour.lean`).
-/

namespace MobilityMatters.Survey.Dispersion.CoverSim

open Classical
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Survey.Dispersion.CoverDFS
open MobilityMatters.Survey.Dispersion.CoverAbs

variable {n D k : ℕ}

/-- The node an action leads to. -/
def moveTo (G : PortGraph (Fin n) D) (v : Fin n) : AgentAct (Fin D) → Fin n
  | .stay => v
  | .leave q => G.nbr v q
  | .terminate => v

/-- What an agent reads of the co-located agents: their keys (labels) and records. -/
noncomputable def obs (C : Ctx n D k) (pos : Fin k → Fin n) (rec : Fin k → St) (i : Fin k) :
    Multiset Ag :=
  (Finset.univ.filter (fun a => a ≠ i ∧ pos a = pos i)).val.map (fun a => (C.lab a, rec a))

/-- The outcome of the rule for the agent `i` in the configuration `(pos, rec)`. -/
noncomputable def out (C : Ctx n D k) (pos : Fin k → Fin n) (rec : Fin k → St) (i : Fin k) :
    St × AgentAct ℕ :=
  rule (C.G.degree (pos i)) (arrN D (C.G.rev (pos i))) (C.lab i, rec i) (obs C pos rec i)

/-- **A synchronous run of the rule** from the rooted start. -/
structure CRun (C : Ctx n D k) where
  pos : ℕ → Fin k → Fin n
  rc : ℕ → Fin k → St
  hstep : ∀ t i,
    pos (t + 1) i = moveTo C.G (pos t i) (toAct D (out C (pos t) (rc t) i).2) ∧
    rc (t + 1) i = (out C (pos t) (rc t) i).1
  hpos0 : ∀ i, pos 0 i = C.root
  hrec0 : ∀ i, rc 0 i = {}

/-! ## The configurations of a cycle -/

/-- A port, as a number. -/
def oN (o : Option (Fin D)) : Option ℕ := o.map Fin.val

/-- The code of a mode in the record. -/
def modeCode : Mode → ℕ
  | .scan => 1
  | .tdown => 2
  | .tup => 3

section real

variable (C : Ctx n D k) (σ : LS n D k)

/-- The **rank** of an agent among the free agents (by label). -/
noncomputable def rank (a : Fin k) : ℕ := (σ.freeS.filter (fun b => C.lab b < C.lab a)).card

/-- The port the free agent `a` probes in the cycle, if any: the agent of rank `r` probes the
port `base + r - e` of the head. -/
noncomputable def probePort (a : Fin k) : Option (Fin D) :=
  if h : σ.mode = .scan ∧ σ.e ≤ rank C σ a ∧ σ.base + (rank C σ a - σ.e) < deg C σ.head then
    some ⟨σ.base + (rank C σ a - σ.e), lt_of_lt_of_le h.2.2 (C.G.degree_le _)⟩
  else none

/-- A coverer that has not stopped: it visits its covered child in the round `≡ 2`. -/
def Act (x : Fin n) (q : Fin D) : Prop :=
  σ.occ x ∧ (σ.sd x).cov = some q ∧ (σ.sd x).stp = false

/-- The node of a settler in the round `≡ 2`. -/
noncomputable def setPos2 (x : Fin n) : Fin n :=
  match (σ.sd x).cov with
  | some q => if (σ.sd x).stp = false then C.G.nbr x q else x
  | none => x

/-- A settled agent stands on `w` in the round `≡ 2`. -/
def Seen2 (w : Fin n) : Prop := ∃ x, σ.occ x ∧ setPos2 C σ x = w

/-- The parent port a free agent on the head reads off a visiting coverer in the round `≡ 2`. -/
noncomputable def actPu : Option ℕ :=
  if h : ∃ x q, Act σ x q ∧ C.G.nbr x q = σ.head then
    some (C.G.rev (Classical.choose h) (Classical.choose (Classical.choose_spec h))).val
  else none

/-- **The position of an agent in the round `4 j + r`** of the cycle of `σ`. -/
noncomputable def posR (r : ℕ) (a : Fin k) : Fin n :=
  match σ.home a with
  | some x => if r = 2 then setPos2 C σ x else x
  | none =>
    if r = 1 ∨ r = 2 then
      (match probePort C σ a with
        | some p => C.G.nbr σ.head p
        | none => σ.head)
    else σ.head

/-- The record of the settler of `x`, with clock `c`, last child of the covered child `lcu` and
stop flag `stp`. -/
noncomputable def setRec (x : Fin n) (c : ℕ) (lcu : Option (Fin D)) (stp : Bool) : St :=
  { clk := c, set := true, par := oN (σ.sd x).par, ps := oN (σ.sd x).ps,
    lc := oN (σ.sd x).lc, cov := oN (σ.sd x).cov, lcu := oN lcu,
    pu := (σ.sd x).cov.map (fun q => (C.G.rev x q).val), stp := stp }

/-- The record of a free agent, with clock `c`, before the probe fields. -/
def grpRec (c : ℕ) : St :=
  { clk := c, mode := modeCode σ.mode, base := σ.base, cnt := σ.cnt, lcH := oN σ.lcH,
    ptr := oN σ.ptr }

/-- **The record of an agent in the round `4 j + r`** of the cycle of `σ`. -/
noncomputable def recR (r : ℕ) (a : Fin k) : St :=
  match σ.home a with
  | some x =>
    if r = 0 then
      setRec C σ x 0 (if σ.depP = true ∧ x = σ.head then none else (σ.sd x).lcu) (σ.sd x).stp
    else if r = 3 then setRec C σ x 3 (σ.sd x).lcu ((pre C σ).sd x).stp
    else setRec C σ x r (σ.sd x).lcu (σ.sd x).stp
  | none =>
    if r = 0 then
      { grpRec σ 0 with dep := if σ.depP = true then some (oN (σ.sd σ.head).lcu) else none }
    else
      match probePort C σ a with
      | some p =>
        let w := C.G.nbr σ.head p
        { grpRec σ r with
          pp := some p.val, rp := (C.G.rev σ.head p).val,
          ob := if r = 1 then false
            else if r = 2 then decide (σ.occ w)
            else (decide (σ.occ w) || decide (Seen2 C σ w)) }
      | none => if r = 3 then { grpRec σ 3 with pH := actPu C σ } else grpRec σ r

end real

end MobilityMatters.Survey.Dispersion.CoverSim
