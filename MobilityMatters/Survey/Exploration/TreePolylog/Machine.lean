module

public import MobilityMatters.Survey.Exploration.TreePolylog.Count

@[expose] public section

/-!
# The register machine of the tree explorer

The algorithm of `proof/tree-polylog-progress.md` (§1), as a machine with one transition per
activation.  The state is an **outer frame** (the level `k` of the top loop at the start, the
port being tried, whether all ports so far succeeded, whether the agent has halted) and a
**stack of frames**, one for each active call `Explore_j(x, p)`.

A transition reads the degree `deg` of the current node and its arrival map `rv` (the port by
which the neighbour through a port is entered), and returns an optional port to leave by.
-/

namespace MobilityMatters.Survey.Exploration.TreePolylog

/-- The control point of a frame. -/
inductive Ctl where
  /-- about to leave the base through port `p` -/
  | start (p : ℕ)
  /-- just arrived at a node of the descent -/
  | arrive
  /-- scanning the ports from `i` on (`r = true`: a recovery scan, `false`: the descent's) -/
  | scan (r : Bool) (i : ℕ)
  /-- waiting for the sub-call on port `i` of a scan -/
  | wait (r : Bool) (i : ℕ)
  /-- the descent's decision after its scan -/
  | decide
  /-- waiting for the value of the parent side -/
  | vawait
  /-- about to go down through the heavy port -/
  | descend
  /-- return mode: about to go up through the parent port -/
  | retMove
  /-- return mode: choosing the parent port after a recovery scan -/
  | recDecide
  /-- back at the base: deliver the result -/
  | fin
  deriving DecidableEq

/-- A frame of the call `Explore_lvl`. -/
structure Frame where
  lvl : ℕ
  ctl : Ctl
  /-- depth on the descent path (the base is at depth `0`) -/
  d : ℕ := 0
  /-- number of walks counted so far -/
  N : ℕ := 0
  /-- the parent port at the current node -/
  a : ℕ := 0
  /-- the heavy port (descent) or the excluded port (recovery) -/
  h : ℕ := 0
  /-- scan accumulators: sum of OK values, number of FAILs, a FAIL port, max OK value and its
  port -/
  S : ℕ := 0
  F : ℕ := 0
  fp : ℕ := 0
  mx : ℕ := 0
  mp : ℕ := 0
  /-- the result, in return mode -/
  res : Option ℕ := none
  /-- the entries `(depth, parent port)` of the nodes whose parent port is not recoverable -/
  ent : List (ℕ × ℕ) := []
  deriving DecidableEq

/-- The outer frame: the top loop at the start. -/
structure Outer where
  k : ℕ
  i : ℕ
  ok : Bool
  halted : Bool
  deriving DecidableEq

/-- The state of the machine. -/
abbrev St : Type := Outer × List Frame

/-- `cap j = 2^j - 1`: the largest branch `Explore_j` succeeds on. -/
def cap (j : ℕ) : ℕ := 2 ^ j - 1

/-- A new frame for `Explore_j` through port `p`. -/
def newFrame (j p : ℕ) : Frame := { lvl := j, ctl := .start p }

/-- The scan accumulators after the result `r` of port `i`. -/
def accum (f : Frame) (i : ℕ) (r : Option ℕ) : Frame :=
  match r with
  | none => { f with F := f.F + 1, fp := i }
  | some v =>
    { f with S := f.S + v, mx := if f.mx < v then v else f.mx,
             mp := if f.mx < v then i else f.mp }

/-- The entries after the value `r` of the parent side: push `(d, a)` when the parent is not the
strict unique maximum (its value is OK and at most the largest light value). -/
def pushEnt (g : Frame) (r : Option ℕ) : List (ℕ × ℕ) :=
  match r with
  | some v => if v ≤ g.mx then (g.d, g.a) :: g.ent else g.ent
  | none => g.ent

/-- **Delivering a result** to the frame below (or to the outer frame). -/
def recv (r : Option ℕ) : St → St
  | (o, []) => ({ o with ok := o.ok && r.isSome, i := o.i + 1 }, [])
  | (o, g :: K) =>
    match g.ctl with
    | .wait b i => (o, { accum g i r with ctl := .scan b (i + 1) } :: K)
    | .vawait => (o, { g with ctl := .descend, ent := pushEnt g r } :: K)
    | _ => (o, g :: K)

/-- The parent port chosen by a recovery scan when no entry applies. -/
def recPort (f : Frame) : ℕ := if 1 ≤ f.F then f.fp else f.mp

/-- The frame after a recovery decision. -/
def recDec (f : Frame) : Frame :=
  match f.ent with
  | (dd, pp) :: rest =>
    if dd = f.d then { f with a := pp, ent := rest, ctl := .retMove }
    else { f with a := recPort f, ctl := .retMove }
  | [] => { f with a := recPort f, ctl := .retMove }

/-- The step of a frame on top of the stack. -/
def fstep (deg : ℕ) (rv : ℕ → ℕ) (o : Outer) (f : Frame) (K : List Frame) : Option ℕ × St :=
  match f.ctl with
  | .start p =>
    if f.lvl = 0 then (none, recv none (o, K))
    else (some p, (o, { f with ctl := .arrive, d := 1, a := rv p, N := 0 } :: K))
  | .arrive =>
    (none, (o, { f with ctl := .scan false 0, N := f.N + 1, S := 0, F := 0, fp := 0, mx := 0,
                        mp := 0 } :: K))
  | .scan b i =>
    if deg ≤ i then (none, (o, { f with ctl := if b then .recDecide else .decide } :: K))
    else if i = (if b then f.h else f.a) then (none, (o, { f with ctl := .scan b (i + 1) } :: K))
    else (none, (o, newFrame (f.lvl - 1) i :: { f with ctl := .wait b i } :: K))
  | .wait _ _ => (none, (o, f :: K))
  | .decide =>
    if cap f.lvl < f.N + f.S then
      (none, (o, { f with N := f.N + f.S, ctl := .retMove, res := none } :: K))
    else if f.F = 0 then
      (none, (o, { f with N := f.N + f.S, ctl := .retMove, res := some (f.N + f.S) } :: K))
    else if 2 ≤ f.F then
      (none, (o, { f with N := f.N + f.S, ctl := .retMove, res := none } :: K))
    else
      (none, (o, newFrame (f.lvl - 1) f.a ::
        { f with N := f.N + f.S, h := f.fp, ctl := .vawait } :: K))
  | .vawait => (none, (o, f :: K))
  | .descend => (some f.h, (o, { f with ctl := .arrive, d := f.d + 1, a := rv f.h } :: K))
  | .retMove =>
    if f.d ≤ 1 then (some f.a, (o, { f with ctl := .fin, d := 0 } :: K))
    else (some f.a, (o, { f with ctl := .scan true 0, d := f.d - 1, h := rv f.a, S := 0, F := 0,
                                 fp := 0, mx := 0, mp := 0 } :: K))
  | .recDecide => (none, (o, recDec f :: K))
  | .fin => (none, recv f.res (o, K))

/-- **One transition of the machine.** -/
def mstep (deg : ℕ) (rv : ℕ → ℕ) : St → Option ℕ × St
  | (o, []) =>
    if o.halted then (none, (o, []))
    else if o.i < deg then (none, (o, [newFrame o.k o.i]))
    else if o.ok then (none, ({ o with halted := true }, []))
    else (none, ({ k := o.k + 1, i := 0, ok := true, halted := false }, []))
  | (o, f :: K) => fstep deg rv o f K

/-- The initial state: level `1`, port `0`. -/
def st0 : St := ({ k := 1, i := 0, ok := true, halted := false }, [])

/-! ## The machine on a port graph -/

section graph

open MobilityMatters.Graphs.AgentsRound

variable {V : Type*} {D : ℕ} (G : PortGraph V D)

/-- The arrival map of a node, on numbers (`0` off the valid ports). -/
def rvAt (x : V) (q : ℕ) : ℕ :=
  if h : q < G.degree x then (G.rev x ⟨q, lt_of_lt_of_le h (G.degree_le x)⟩).val else 0

/-- The move: through a valid port, or stay. -/
def moveAt (x : V) : Option ℕ → V
  | some q => if h : q < G.degree x then G.nbr x ⟨q, lt_of_lt_of_le h (G.degree_le x)⟩ else x
  | none => x

/-- **The configuration map**: one activation of the agent at `x` in state `s`. -/
def Fs (c : V × St) : V × St :=
  let r := mstep (G.degree c.1) (rvAt G c.1) c.2
  (moveAt G c.1 r.1, r.2)

theorem Fs_def (x : V) (s : St) :
    Fs G (x, s) = (moveAt G x (mstep (G.degree x) (rvAt G x) s).1,
      (mstep (G.degree x) (rvAt G x) s).2) := rfl

end graph

end MobilityMatters.Survey.Exploration.TreePolylog
