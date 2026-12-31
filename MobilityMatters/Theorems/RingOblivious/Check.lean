module

public import MobilityMatters.Theorems.RingOblivious.Core

@[expose] public section

/-!
# A checker for adversary certificates (three oblivious robots on a ring)

This file is pure computation on the integer line. A *pattern* `p` gives the starting
positions of three robots. A *state* `δ` gives each robot's displacement from its start,
always `-1`, `0` or `1`. A *partial table* says what the algorithm does on some of the
seven possible views.

A certificate is a lasso: a list of states starting at `δ = 0`, the robots activated in
each round, and an index `j` where the loop closes. `certOK` checks that every round is
a legal SSYNC round and that every robot is activated inside the loop.
-/

namespace MobilityMatters.Theorems.RingOblivious

/-- Three values, one per robot. -/
structure T3 (α : Type) where
  a : α
  b : α
  c : α
deriving DecidableEq, Repr

/-- The value for robot `i`. -/
def T3.get {α : Type} (t : T3 α) : Fin 3 → α
  | 0 => t.a
  | 1 => t.b
  | 2 => t.c

/-- A lasso: states, the activated robots of each round, and where the loop closes. -/
structure Cert where
  sts : List (T3 ℤ)
  lbl : List (T3 Bool)
  j : ℕ

/-- A decision tree over the algorithm's choices. `node2` splits a symmetric view
(stay / move), `node3` an asymmetric one (stay / towards fewer / towards more). -/
inductive Tree
  | leaf (c : Cert)
  | node2 (v : Fin 7) (k0 k1 : Tree)
  | node3 (v : Fin 7) (k0 k1 k2 : Tree)

/-- The number of a view. -/
def vidx (o a b : ℕ) : Option (Fin 7) :=
  (List.finRange 7).find? fun v => viewOf v == (o, a, b)

/-- What the algorithm is known to do: `0` stay, `1` towards the emptier neighbour
(for a symmetric view: move), `2` towards the fuller neighbour. -/
abbrev PTable := Fin 7 → Option ℕ

/-- Robots at position `y` on the line. -/
def lcnt (q : Fin 3 → ℤ) (y : ℤ) : ℕ :=
  (if q 0 = y then 1 else 0) + (if q 1 = y then 1 else 0) + (if q 2 = y then 1 else 0)

/-- May robot `i` move by `e` in configuration `q`, given what is known of the algorithm? -/
def moveOK (π : PTable) (q : Fin 3 → ℤ) (i : Fin 3) (e : ℤ) : Bool :=
  match vidx (lcnt q (q i)) (min (lcnt q (q i - 1)) (lcnt q (q i + 1)))
      (max (lcnt q (q i - 1)) (lcnt q (q i + 1))) with
  | none => false
  | some v =>
    match π v with
    | none => false
    | some d => allowed d (lcnt q (q i - 1)) (lcnt q (q i + 1)) e

/-- Each robot within distance one of its start. -/
def inBox (δ : T3 ℤ) : Bool :=
  (List.finRange 3).all fun i => decide (-1 ≤ δ.get i ∧ δ.get i ≤ 1)

/-- One SSYNC round from `δ` to `δ'`, activating the robots in `S`. -/
def stepOK (π : PTable) (p δ : T3 ℤ) (S : T3 Bool) (δ' : T3 ℤ) : Bool :=
  (S.a || S.b || S.c) && inBox δ' &&
    (List.finRange 3).all fun i =>
      if S.get i then moveOK π (fun k => p.get k + δ.get k) i (δ'.get i - δ.get i)
      else δ'.get i == δ.get i

/-- The state after state number `k`. -/
def Cert.next (c : Cert) (k : ℕ) : ℕ := if k + 1 < c.sts.length then k + 1 else c.j

/-- The zero state and the empty activation, used as defaults. -/
def z3 : T3 ℤ := ⟨0, 0, 0⟩
def f3 : T3 Bool := ⟨false, false, false⟩

/-- Is the certificate a legal fair lasso? -/
def certOK (π : PTable) (p : T3 ℤ) (c : Cert) : Bool :=
  c.sts.length == c.lbl.length && decide (0 < c.sts.length) && decide (c.j < c.sts.length) &&
    c.sts.head? == some z3 && c.sts.all inBox &&
    (List.range c.sts.length).all (fun k =>
      stepOK π p (c.sts.getD k z3) (c.lbl.getD k f3) (c.sts.getD (c.next k) z3)) &&
    (List.finRange 3).all fun i =>
      (List.range c.sts.length).any fun k => decide (c.j ≤ k) && (c.lbl.getD k f3).get i

/-- Offsets that a robot can see the effect of: `-3, …, 3`. -/
def L7 : List ℤ := [-3, -2, -1, 0, 1, 2, 3]

/-- Robots further apart than this never interact. -/
def far : ℤ := 100

/-- The starting patterns, up to translation. -/
def patterns : List (T3 ℤ) :=
  (L7.flatMap fun a => L7.map fun b => ⟨0, a, b⟩) ++
  (L7.flatMap fun k1 => (L7.filter fun k3 => decide (4 ≤ |k1 + k3|)).map
    fun k3 => ⟨0, k1, k1 + k3⟩) ++
  (L7.flatMap fun k2 => (L7.filter fun k3 => decide (4 ≤ |k2 - k3|)).map
    fun k3 => ⟨0, k2 - k3, k2⟩) ++
  (L7.flatMap fun k => [⟨0, k, far⟩, ⟨0, far, k⟩, ⟨0, far, far + k⟩]) ++ [⟨0, far, 2 * far⟩]

/-- Record one more decision. -/
def upd (π : PTable) (v : Fin 7) (d : ℕ) : PTable := fun w => if w = v then some d else π w

/-- Check every leaf of a decision tree, with the decisions made on the way down. -/
def checkTree (π : PTable) (p : T3 ℤ) : Tree → Bool
  | .leaf c => certOK π p c
  | .node2 v k0 k1 => isSym v && checkTree (upd π v 0) p k0 && checkTree (upd π v 1) p k1
  | .node3 v k0 k1 k2 =>
    checkTree (upd π v 0) p k0 && checkTree (upd π v 1) p k1 && checkTree (upd π v 2) p k2

/-- The leaf of the tree chosen by a full table `T`. -/
def lookup (T : Fin 7 → ℕ) : Tree → Cert
  | .leaf c => c
  | .node2 v k0 k1 => if T v = 0 then lookup T k0 else lookup T k1
  | .node3 v k0 k1 k2 => if T v = 0 then lookup T k0 else if T v = 1 then lookup T k1
      else lookup T k2

end MobilityMatters.Theorems.RingOblivious
