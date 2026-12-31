module

public import MobilityMatters.Graphs.AgentsRound

@[expose] public section

/-!
# The covering DFS: the abstract cycle machine (6 Nov 2026)

The program of `CoverDFS.lean` works in **cycles** of four synchronous rounds.  This file
describes the state of the system at the start of a cycle (`LS`: the settled agents and the
data of their nodes, the empty nodes, the data the group shares) and the effect of one cycle
(`step`), as functions of the state.  `CoverDFSSim.lean` proves that four engine rounds are
one `step`.

* A **scan** cycle (`stepScan`): the free agents probe the next `W = F - e` ports of the head
  (`e = 1` free agent stays on an empty head, to meet its coverer); the group moves forward
  through the smallest port that leads to an unvisited node (`doFwd`), or back through the
  parent port when the ports of the head are exhausted (`doBwd`), or the scan goes on
  (`doCont`).  A backward move out of an empty node hands its last child to the coverer
  (`lcu`): the engine does it in the first round of the next cycle (`depP`).
* A **tour** cycle (`stepTour`): the group retraces the DFS walk backwards, going down through
  the pointer `eff` (`doDown`) or up through the parent port (`doUp`), and fills an empty node
  when it leaves it upwards.
* In every cycle a coverer whose covered child holds a settled agent **stops** (`pre`).

The ghost data (`lpar`, `llc`, `anc`, `sc`, the DFS walk `mvf`/`M`, the counters) are not read
by the agents; they carry the invariants.
-/

namespace MobilityMatters.Survey.Dispersion.CoverAbs

open Classical
open MobilityMatters.Graphs.AgentsRound

variable {n D k : ℕ}

/-- Adjacency through a port. -/
def Adj (G : PortGraph (Fin n) D) (a b : Fin n) : Prop :=
  ∃ q : Fin D, q.val < G.degree a ∧ G.nbr a q = b

/-- **The context**: the graph, the labels (injective), the root, `0 < k ≤ n`, connectivity,
no loops. -/
structure Ctx (n D k : ℕ) where
  G : PortGraph (Fin n) D
  lab : Fin k → ℕ
  hlab : Function.Injective lab
  root : Fin n
  hk : 0 < k
  hkn : k ≤ n
  hconn : ∀ u v, Relation.ReflTransGen (Adj G) u v
  hloop : ∀ v (p : Fin D), p.val < G.degree v → G.nbr v p ≠ v

/-- The data of the settler of a node. -/
@[ext] structure SD (D : ℕ) where
  par : Option (Fin D) := none
  ps : Option (Fin D) := none
  lc : Option (Fin D) := none
  cov : Option (Fin D) := none
  lcu : Option (Fin D) := none
  stp : Bool := false

/-- The mode of the group: scanning (the DFS), or the tour (going down, going up). -/
inductive Mode where
  | scan
  | tdown
  | tup
  deriving DecidableEq

/-- A move of the DFS walk: forward (to a new child) or backward (to the parent). -/
structure Mv (n : ℕ) where
  src : Fin n
  dst : Fin n
  fwd : Bool

/-- **The state at the start of a cycle.** -/
structure LS (n D k : ℕ) where
  home : Fin k → Option (Fin n)
  sd : Fin n → SD D
  emp : Finset (Fin n)
  head : Fin n
  mode : Mode
  base : ℕ
  cnt : ℕ
  lcH : Option (Fin D)
  depP : Bool
  ptr : Option (Fin D)
  -- ghosts
  lpar : Fin n → Option (Fin D)
  llc : Fin n → Option (Fin D)
  anc : Fin n → Finset (Fin n)
  sc : Fin n → ℕ
  mvf : ℕ → Mv n
  M : ℕ
  nb : ℕ
  ti : ℕ
  fb : ℕ
  wsum : ℕ

namespace LS

variable (σ : LS n D k)

/-- The node holds a settled agent. -/
def occ (v : Fin n) : Prop := ∃ a, σ.home a = some v

/-- The node is visited: it holds a settled agent, or it is empty (and covered). -/
def vis (v : Fin n) : Prop := σ.occ v ∨ v ∈ σ.emp

/-- The free agents. -/
noncomputable def freeS : Finset (Fin k) := Finset.univ.filter (fun a => σ.home a = none)

/-- The number of free agents. -/
noncomputable def F : ℕ := σ.freeS.card

/-- The number of free agents that stay on the head during the probes: one on an empty
head. -/
noncomputable def e : ℕ := if σ.occ σ.head then 0 else 1

/-- The width of a batch of probes. -/
noncomputable def W : ℕ := σ.F - σ.e

end LS

section defs

variable (C : Ctx n D k) (σ : LS n D k)

/-- The degree of a node. -/
abbrev deg (v : Fin n) : ℕ := C.G.degree v

/-- The free agent of smallest label. -/
noncomputable def minFree : Option (Fin k) :=
  if h : σ.freeS.Nonempty then some (Classical.choose (σ.freeS.exists_min_image C.lab h))
  else none

/-- The ports of the batch that lead to unvisited nodes. -/
noncomputable def U : Finset (Fin D) :=
  Finset.univ.filter (fun p : Fin D => σ.base ≤ p.val ∧ p.val < σ.base + σ.W ∧
    p.val < deg C σ.head ∧ ¬ σ.vis (C.G.nbr σ.head p))

/-- The smallest of them. -/
noncomputable def minU : Option (Fin D) :=
  if h : (U C σ).Nonempty then some ((U C σ).min' h) else none

/-- The parent port of the head, as the group reads it: its settler's, or (an empty head) the
one its coverer keeps. -/
noncomputable def upPort : Option (Fin D) :=
  if σ.occ σ.head then (σ.sd σ.head).par else σ.lpar σ.head

/-- **The stops**: a coverer whose covered child holds a settled agent stops. -/
noncomputable def pre : LS n D k :=
  { σ with
    sd := fun x => { σ.sd x with
      stp := (σ.sd x).stp || (match (σ.sd x).cov with
        | some q => decide (σ.occ (C.G.nbr x q))
        | none => false) } }

/-- The data of the head after a forward move through `q`. -/
def sdFwd (s : SD D) (q : Fin D) : SD D :=
  if s.cov = none then { s with lc := some q, cov := some q } else { s with lc := some q }

/-- The new node is left empty: the head is settled and covers nothing yet. -/
def First (σ : LS n D k) : Prop := σ.occ σ.head ∧ (σ.sd σ.head).cov = none

/-- **A forward move through `q`**: to the new node `u`; the new node is left empty when the
head is settled and covers nothing yet (and the head then covers it), otherwise the free agent
of smallest label settles on it.  The scan stops when the free agents are as many as the empty
nodes. -/
noncomputable def doFwd (q : Fin D) : LS n D k :=
  let s := pre C σ
  let h := σ.head
  let u := C.G.nbr h q
  let sdH : Fin n → SD D := if σ.occ h then Function.update s.sd h (sdFwd (s.sd h) q) else s.sd
  { s with
    home := if First σ then σ.home else
      (match minFree C σ with
        | some a0 => Function.update σ.home a0 (some u)
        | none => σ.home),
    sd := if First σ then sdH else
      Function.update sdH u { par := some (C.G.rev h q), ps := σ.lcH },
    emp := if First σ then insert u σ.emp else σ.emp,
    cnt := if First σ then σ.cnt + 1 else σ.cnt,
    head := u, base := 0, lcH := none, depP := false, ptr := none,
    mode := if σ.F = σ.cnt + 1 then .tdown else .scan,
    lpar := Function.update σ.lpar u (some (C.G.rev h q)),
    llc := Function.update σ.llc h (some q),
    anc := Function.update σ.anc u (insert h (σ.anc h)),
    sc := Function.update σ.sc h (q.val + 1),
    mvf := Function.update σ.mvf σ.M ⟨h, u, true⟩,
    M := σ.M + 1, ti := σ.M + 1 }

/-- **A backward move through the parent port `b`**; out of an empty node, the group hands the
node's last child to its coverer. -/
noncomputable def doBwd (b : Fin D) : LS n D k :=
  let s := pre C σ
  let h := σ.head
  let x := C.G.nbr h b
  { s with
    head := x,
    base := (C.G.rev h b).val + 1,
    lcH := some (C.G.rev h b),
    sd := if σ.occ h then s.sd else Function.update s.sd x { s.sd x with lcu := σ.lcH },
    depP := decide (¬ σ.occ h),
    sc := Function.update σ.sc h (deg C h),
    mvf := Function.update σ.mvf σ.M ⟨h, x, false⟩,
    M := σ.M + 1, nb := σ.nb + 1 }

/-- **The scan continues**: every probe of the batch met a visited node. -/
noncomputable def doCont : LS n D k :=
  let s := pre C σ
  { s with
    base := σ.base + σ.W,
    depP := false,
    sc := Function.update σ.sc σ.head (σ.base + σ.W),
    fb := σ.fb + 1,
    wsum := σ.wsum + σ.W }

/-- **One cycle of the DFS.** -/
noncomputable def stepScan : LS n D k :=
  match minU C σ with
  | some q => doFwd C σ q
  | none =>
    if deg C σ.head ≤ σ.base + σ.W then
      match upPort σ with
      | some b => doBwd C σ b
      | none => { pre C σ with depP := false }
    else doCont C σ

/-- The pointer the tour follows at the head. -/
noncomputable def eff : Option (Fin D) :=
  if σ.mode = .tdown then (if σ.occ σ.head then (σ.sd σ.head).lc else σ.ptr) else σ.ptr

/-- **The tour goes down through `q`.** -/
noncomputable def doDown (q : Fin D) : LS n D k :=
  let s := pre C σ
  let h := σ.head
  { s with
    head := C.G.nbr h q, mode := .tdown, depP := false,
    ptr := (if σ.occ h ∧ (σ.sd h).cov = some q then (σ.sd h).lcu else none),
    ti := σ.ti - 1 }

/-- The head is filled: it is empty and a free agent is left. -/
def Fills (σ : LS n D k) : Prop := ¬ σ.occ σ.head ∧ σ.freeS.Nonempty

/-- **The tour finishes the head and goes up**; an empty head is filled by the free agent of
smallest label. -/
noncomputable def doUp : LS n D k :=
  let s := pre C σ
  let h := σ.head
  { s with
    home := if Fills σ then
        (match minFree C σ with
          | some a0 => Function.update σ.home a0 (some h)
          | none => σ.home)
      else σ.home,
    emp := if Fills σ then σ.emp.erase h else σ.emp,
    sd := if Fills σ then Function.update s.sd h ({ stp := true } : SD D) else s.sd,
    depP := false,
    head := (match upPort σ with
      | some b => C.G.nbr h b
      | none => h),
    mode := (match upPort σ with
      | some _ => .tup
      | none => σ.mode),
    ptr := (match upPort σ with
      | some _ => if σ.occ h then (σ.sd h).ps else none
      | none => σ.ptr),
    ti := (match upPort σ with
      | some _ => σ.ti - 1
      | none => σ.ti) }

/-- **One cycle of the tour.** -/
noncomputable def stepTour : LS n D k :=
  match eff σ with
  | some q => doDown C σ q
  | none => doUp C σ

/-- **One cycle.** -/
noncomputable def step : LS n D k :=
  match σ.mode with
  | .scan => stepScan C σ
  | _ => stepTour C σ

/-- The agent of smallest label. -/
noncomputable def a0 : Fin k :=
  Classical.choose ((Finset.univ : Finset (Fin k)).exists_min_image C.lab
    ⟨⟨0, C.hk⟩, Finset.mem_univ _⟩)

/-- **The state after the first round**: the agent of smallest label settled on the root. -/
noncomputable def init : LS n D k where
  home := fun a => if a = a0 C then some C.root else none
  sd := fun _ => {}
  emp := ∅
  head := C.root
  mode := if k = 1 then .tdown else .scan
  base := 0
  cnt := 0
  lcH := none
  depP := false
  ptr := none
  lpar := fun _ => none
  llc := fun _ => none
  anc := fun _ => ∅
  sc := fun _ => 0
  mvf := fun _ => ⟨C.root, C.root, true⟩
  M := 0
  nb := 0
  ti := 0
  fb := 0
  wsum := 0

/-- The state at the start of the cycle `j`. -/
noncomputable def run (j : ℕ) : LS n D k := (step C)^[j] (init C)

end defs

end MobilityMatters.Survey.Dispersion.CoverAbs
