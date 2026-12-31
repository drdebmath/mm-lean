module

public import MobilityMatters.Survey.MapConstruction.Single
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Map construction from a marked start: Algorithm 2 of [Chalopin2010Map] and its bounds

The model is `model_single_marked` of `Single.lean`.  Paper: [Chalopin2010Map], Prop. 9 (p. 130) and
Algorithm 2 (p. 131).  `n` nodes, `m` edges, maximum degree `Δ` (the paper's `d`).

| Source | Lean | Status |
|---|---|---|
| generated row `obligation_Chalopin2010Map_single_2` (memory `O(n Δ log n)`, time `O(n³ Δ)`) | `Chalopin2010Map_single_2_at_model` | PROVED |
| Prop. 9, p. 130: one algorithm, no knowledge of the graph, `O(n³ d)` steps, `O(n d log n)` memory | `prop9_no_knowledge` (constants 4 and 110) | PROVED |
| Prop. 9, proof: the map "is an exact copy of G" | `solver_solves`, `finished` | PROVED |
| Prop. 9, proof: at most `n` root paths, each of length at most `n`, for each explored edge | `solver_time` (`m (2(n-1)² + 2) + 2(n-1)²` moves) | PROVED |
| Prop. 9, proof: the memory holds `Map` and `T`; `ROOT_PATHS` is obtained from `T` | `solver_bits` (`memBound n Δ` bits), `up` | PROVED |
| Prop. 9, proof: "the sequence of labels on the path from the homebase r to each node in T is unique" | `Path.start_unique` | PROVED |
| Algorithm 2: the start itself is never tested (`ROOT_PATHS := ∅` at the beginning) | `Inv.not_start` | PROVED: harmless |
| Prop. 9, proof: `T` is a spanning tree (as a separate statement); the tree paths are shortest | none | NOT STATED |
| rows `obligation_Chalopin2010Map_single_0`, `_1` (Props. 6, 7) | none | STATED ONLY |

**The algorithm** (`mach`).  Nodes get the numbers `0, 1, …` in the order of discovery, so the queue
is `v, v + 1, …`.  At `v` the agent takes the next unexplored port and arrives at a node `x`.  For
each known node `i = 1, 2, …` it follows from `x` the labels of the tree path from `i` to the start,
and compares both labels of every edge.  If it ends at the marked start, `x` is the node `i`: a
cross-edge is stored and the agent walks down the tree to `v`.  If a label differs, a port is
missing, or the end is not marked, it walks back to `x`.  When all tests fail, `x` is a new node: it
is stored with its tree edge and the agent steps back to `v`.  After the last port of `v` it walks
through the start to `v + 1`, and it stops when the queue is empty.

**The start is never tested.**  This is right, provided that a stored edge counts as explored at
both of its ends, as Algorithm 2 says for cross-edges ("Update the number of explored edges at the
node Start(P)") and as is done here for tree edges too.  The start is processed first; when another
node is processed all edges of the start are explored, and the graph has no loop.

**The memory** (`encS`) is one self-delimiting bit string: the tree, the edges, four numbers and the
current phase with at most two port sequences.  The agent decodes it, makes one step (`mach`) and
encodes the result.  `bits` is the length of the longest such string.  A step without a move is an
attempt to leave by a missing port (reading D4 of `Single.lean`), which costs no traversal; the
memory of these steps is counted.

**The knowledge.**  `solver` is the same agent for every known bound `N`; it is not told `n`, `m` or
`Δ`.
-/

namespace MobilityMatters.Survey.MapConstruction.SingleProof

open MobilityMatters.Formalization
open MobilityMatters.Survey.MapConstruction.Single

/-! ## Self-delimiting codes -/

/-- A self-delimiting code: the decoder reads one value and returns the rest of the string. -/
structure Codec (α : Type) where
  /-- the code word -/
  enc : α → List Bool
  /-- read one value -/
  dec : List Bool → α × List Bool
  law : ∀ a r, dec (enc a ++ r) = (a, r)

/-- Binary digits, lowest first, each after a `true`; a `false` ends the number. -/
def encN (x : ℕ) : List Bool :=
  if x = 0 then [false] else true :: decide (x % 2 = 1) :: encN (x / 2)
termination_by x
decreasing_by omega

/-- Read one number. -/
def decN : List Bool → ℕ × List Bool
  | [] => (0, [])
  | false :: r => (0, r)
  | [true] => (0, [])
  | true :: b :: r => (2 * (decN r).1 + b.toNat, (decN r).2)

theorem decN_encN (x : ℕ) (r : List Bool) : decN (encN x ++ r) = (x, r) := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    rw [encN]
    by_cases h : x = 0
    · simp [h, decN]
    · simp only [h, ite_false, List.cons_append, decN, ih (x / 2) (by omega)]
      by_cases h2 : x % 2 = 1
      · simp only [h2, decide_true, Bool.toNat_true, Prod.mk.injEq, and_true]; omega
      · simp only [h2, decide_false, Bool.toNat_false, Prod.mk.injEq, and_true]; omega

theorem encN_len (x : ℕ) : (encN x).length ≤ 2 * Nat.log2 x + 3 := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    rw [encN]
    by_cases h : x = 0
    · simp [h]
    · have h1 := ih (x / 2) (by omega)
      simp only [h, ite_false, List.length_cons]
      by_cases h2 : 2 ≤ x
      · rw [Nat.log2_def x, ite_eq_left h2]; omega
      · have : x = 1 := by omega
        subst this
        have : (encN (1 / 2)).length = 1 := by rw [encN]; rfl
        omega

/-- Numbers. -/
def cN : Codec ℕ := ⟨encN, decN, decN_encN⟩

/-- Pairs. -/
def cP {α β : Type} (c : Codec α) (d : Codec β) : Codec (α × β) where
  enc a := c.enc a.1 ++ d.enc a.2
  dec r := (((c.dec r).1, (d.dec (c.dec r).2).1), (d.dec (c.dec r).2).2)
  law a r := by simp only [List.append_assoc, c.law, d.law]

/-- Read a unary number. -/
def decU : List Bool → ℕ × List Bool
  | [] => (0, [])
  | false :: r => (0, r)
  | true :: r => ((decU r).1 + 1, (decU r).2)

/-- Read `k` values. -/
def decK {α : Type} (c : Codec α) : ℕ → List Bool → List α × List Bool
  | 0, r => ([], r)
  | k + 1, r => ((c.dec r).1 :: (decK c k (c.dec r).2).1, (decK c k (c.dec r).2).2)

/-- Lists: the length in unary, then the elements. -/
def cL {α : Type} (c : Codec α) : Codec (List α) where
  enc l := List.replicate l.length true ++ false :: l.flatMap c.enc
  dec r := decK c (decU r).1 (decU r).2
  law l r := by
    have h1 : ∀ k (r : List Bool), decU (List.replicate k true ++ false :: r) = (k, r) := by
      intro k r
      induction k with
      | zero => rfl
      | succ k ih => simp only [List.replicate_succ, List.cons_append, decU, ih]
    have h2 : ∀ (l : List α) (r : List Bool), decK c l.length (l.flatMap c.enc ++ r) = (l, r) := by
      intro l r
      induction l with
      | nil => rfl
      | cons a l ih =>
        simp only [List.length_cons, List.flatMap_cons, List.append_assoc, decK, c.law, ih]
    simp only [List.append_assoc, List.cons_append, h1, h2]

theorem cL_len {α : Type} (c : Codec α) (k : ℕ) (l : List α)
    (h : ∀ a ∈ l, (c.enc a).length ≤ k) : ((cL c).enc l).length ≤ l.length * (k + 1) + 1 := by
  have : (l.flatMap c.enc).length ≤ l.length * k := by
    induction l with
    | nil => simp
    | cons a l ih =>
      have h1 := h a (by simp)
      have h2 := ih fun b hb => h b (by simp [hb])
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
  simp only [cL, List.length_append, List.length_replicate, List.length_cons]
  rw [Nat.mul_add, Nat.mul_one]
  omega

/-! ## The agent: Algorithm 2 as a machine -/

/-- Four numbers. -/
abbrev Quad : Type := ℕ × ℕ × ℕ × ℕ

/-- The stored tables.  Nodes are numbered `0, 1, …` in the order of discovery, `0` the start. -/
structure Tab where
  /-- the degree of the start -/
  d0 : ℕ
  /-- the tree `T`, latest node first: parent, port at the parent, port at the node, degree -/
  P : List Quad
  /-- the edges of `Map`, latest first: node, port, node, port -/
  E : List Quad
  /-- the node being processed; the queue is `v, v + 1, …` -/
  v : ℕ
  /-- the port being processed -/
  p : ℕ
  /-- the entry port of the edge being tested -/
  q : ℕ

/-- What the agent is doing. -/
inductive Ph where
  /-- before the first look -/
  | start
  /-- walk the ports `w`, then look for the next unexplored port of the node `v` -/
  | goto (w : List ℕ)
  /-- the new edge has just been crossed -/
  | cross
  /-- follow the root path of the node `i`: `r` is left, `b` leads back -/
  | test (i : ℕ) (r : List (ℕ × ℕ)) (b : List ℕ)
  /-- an edge of that path was crossed, and its far label must be `c` -/
  | arr (i c : ℕ) (r : List (ℕ × ℕ)) (b : List ℕ)
  /-- the test of the node `i` failed: walk back along `b` -/
  | undo (i : ℕ) (b : List ℕ)

/-- The structured memory. -/
abbrev St : Type := Tab × Ph

/-- The labelled tree path from the node `i` to the start (`ROOT_PATHS`, computed from `T`). -/
def up : List Quad → ℕ → List (ℕ × ℕ)
  | [], _ => []
  | t :: P, i => if i = P.length + 1 then (t.2.2.1, t.2.1) :: up P t.1 else up P i

/-- The stored degree of the node `i`. -/
def degOf (d0 : ℕ) : List Quad → ℕ → ℕ
  | [], _ => d0
  | t :: P, i => if i = P.length + 1 then t.2.2.2 else degOf d0 P i

/-- The explored (node, port) pairs: both ends of every stored edge. -/
def darts : List Quad → List (ℕ × ℕ)
  | [] => []
  | e :: E => (e.1, e.2.1) :: (e.2.2.1, e.2.2.2) :: darts E

/-- Look up a port in the stored edges. -/
def look : List Quad → ℕ → ℕ → Option (ℕ × ℕ)
  | [], _, _ => none
  | e :: E, i, a =>
    if (i, a) = (e.1, e.2.1) then some (e.2.2.1, e.2.2.2)
    else if (i, a) = (e.2.2.1, e.2.2.2) then some (e.1, e.2.1) else look E i a

/-- The output. -/
def mapOf (τ : Tab) : LabelledMap where
  nodes := Finset.range (τ.P.length + 1)
  deg := degOf τ.d0 τ.P
  port := look τ.E
  home := 0

/-- The ports from the node `i` to the start. -/
def upPorts (P : List Quad) (i : ℕ) : List ℕ := (up P i).map Prod.fst

/-- The ports from the start to the node `i`. -/
def downPorts (P : List Quad) (i : ℕ) : List ℕ := ((up P i).reverse.map Prod.swap).map Prod.fst

/-- **One step of Algorithm 2** (p. 131).  Leaving by the port `w.deg`, which does not exist, is a
stay. -/
def mach (σ : St) (w : SView) : St × SAct :=
  match σ with
  | (τ, .start) => (({ τ with d0 := w.deg }, .goto []), .move w.deg)
  | (τ, .goto (a :: l)) => ((τ, .goto l), .move a)
  | (τ, .goto []) =>
    if τ.p < w.deg then
      if (τ.v, τ.p) ∈ darts τ.E then (({ τ with p := τ.p + 1 }, .goto []), .move w.deg)
      else ((τ, .cross), .move τ.p)
    else if τ.v < τ.P.length then
      (({ τ with v := τ.v + 1, p := 0 },
        .goto (upPorts τ.P τ.v ++ downPorts τ.P (τ.v + 1))), .move w.deg)
    else ((τ, .goto []), .stop (mapOf τ))
  | (τ, .cross) => (({ τ with q := w.entry.getD 0 }, .undo 0 []), .move w.deg)
  | (τ, .undo i (a :: l)) => ((τ, .undo i l), .move a)
  | (τ, .undo i []) =>
    if i < τ.P.length then ((τ, .test (i + 1) (up τ.P (i + 1)) []), .move w.deg)
    else (({ τ with P := (τ.v, τ.p, τ.q, w.deg) :: τ.P
                    E := (τ.v, τ.p, τ.P.length + 1, τ.q) :: τ.E
                    p := τ.p + 1 }, .goto []), .move τ.q)
  | (τ, .test i ((a, c) :: r) b) =>
    if a < w.deg then ((τ, .arr i c r b), .move a) else ((τ, .undo i b), .move w.deg)
  | (τ, .test i [] b) =>
    if w.home = true then
      (({ τ with E := (τ.v, τ.p, i, τ.q) :: τ.E, p := τ.p + 1 }, .goto (downPorts τ.P τ.v)),
        .move w.deg)
    else ((τ, .undo i b), .move w.deg)
  | (τ, .arr i c r b) =>
    if w.entry.getD 0 = c then ((τ, .test i r (w.entry.getD 0 :: b)), .move w.deg)
    else ((τ, .undo i (w.entry.getD 0 :: b)), .move w.deg)

/-! ## The memory as a bit string -/

/-- The phase as numbers and lists. -/
abbrev PhT : Type := ℕ × ℕ × ℕ × List (ℕ × ℕ) × List ℕ

/-- A phase as a tuple with a tag. -/
def Ph.toT : Ph → PhT
  | .start => (0, 0, 0, [], [])
  | .goto w => (1, 0, 0, [], w)
  | .cross => (2, 0, 0, [], [])
  | .test i r b => (3, i, 0, r, b)
  | .arr i c r b => (4, i, c, r, b)
  | .undo i b => (5, i, 0, [], b)

/-- The phase of a tuple. -/
def Ph.ofT : PhT → Ph
  | (0, _) => .start
  | (1, _, _, _, w) => .goto w
  | (2, _) => .cross
  | (3, i, _, r, b) => .test i r b
  | (4, i, c, r, b) => .arr i c r b
  | (_, i, _, _, b) => .undo i b

theorem Ph.ofT_toT (a : Ph) : Ph.ofT a.toT = a := by cases a <;> rfl

/-- Four numbers. -/
def cQ : Codec Quad := cP cN (cP cN (cP cN cN))

/-- The code of a phase tuple. -/
def cT : Codec PhT := cP cN (cP cN (cP cN (cP (cL (cP cN cN)) (cL cN))))

/-- The code of the whole memory. -/
def cS : Codec (Quad × List Quad × List Quad × PhT) := cP cQ (cP (cL cQ) (cP (cL cQ) cT))

/-- **The bit string the agent carries.** -/
def encS (σ : St) : List Bool :=
  cS.enc ((σ.1.d0, σ.1.v, σ.1.p, σ.1.q), σ.1.P, σ.1.E, σ.2.toT)

/-- Read the memory. -/
def decS (b : List Bool) : St :=
  let x := (cS.dec b).1
  (⟨x.1.1, x.2.1, x.2.2.1, x.1.2.1, x.1.2.2.1, x.1.2.2.2⟩, Ph.ofT x.2.2.2)

theorem decS_encS (σ : St) : decS (encS σ) = σ := by
  have := cS.law ((σ.1.d0, σ.1.v, σ.1.p, σ.1.q), σ.1.P, σ.1.E, σ.2.toT) []
  rw [List.append_nil] at this
  unfold decS encS
  rw [this]
  simp only [Ph.ofT_toT]

/-- The memory at the start. -/
def init : St := (⟨0, [], [], 0, 0, 0⟩, .start)

/-- **The agent of Prop. 9**: Algorithm 2 on the encoded memory. -/
def bfs : Agent where
  init := encS init
  act b w := (encS (mach (decS b) w).1, (mach (decS b) w).2)

/-- **The algorithm of row `_2`**: the same agent for every known bound. -/
def solver : Algo := fun _ => bfs

/-- The four numbers are at most `n`. -/
def QLe (n : ℕ) (t : Quad) : Prop := t.1 ≤ n ∧ t.2.1 ≤ n ∧ t.2.2.1 ≤ n ∧ t.2.2.2 ≤ n

/-- The tables are small. -/
structure TSmall (n D : ℕ) (τ : Tab) : Prop where
  sc : QLe n (τ.d0, τ.v, τ.p, τ.q)
  lP : τ.P.length ≤ n
  aP : ∀ t ∈ τ.P, QLe n t
  lE : τ.E.length ≤ n * D
  aE : ∀ t ∈ τ.E, QLe n t

/-- The phase is small. -/
structure PSmall (n : ℕ) (t : PhT) : Prop where
  tag : t.1 ≤ 5
  i : t.2.1 ≤ n
  c : t.2.2.1 ≤ n
  lr : t.2.2.2.1.length ≤ n
  ar : ∀ a ∈ t.2.2.2.1, a.1 ≤ n ∧ a.2 ≤ n
  lb : t.2.2.2.2.length ≤ 2 * n
  ab : ∀ a ∈ t.2.2.2.2, a ≤ n

/-- The memory is small. -/
def Small (n D : ℕ) (σ : St) : Prop := TSmall n D σ.1 ∧ PSmall n σ.2.toT

theorem cN_len {n x : ℕ} (h : x ≤ n) : (cN.enc x).length ≤ 2 * Nat.log2 n + 3 := by
  have h1 := encN_len x
  have h2 : Nat.log2 x ≤ Nat.log2 n := by
    rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]; exact Nat.log_mono_right h
  show (encN x).length ≤ _
  omega

theorem cQ_len {n : ℕ} {t : Quad} (h : QLe n t) :
    (cQ.enc t).length ≤ 4 * (2 * Nat.log2 n + 3) := by
  have h1 := cN_len h.1
  have h2 := cN_len h.2.1
  have h3 := cN_len h.2.2.1
  have h4 := cN_len h.2.2.2
  simp only [cQ, cP, List.length_append]
  omega

/-- **The length of the memory**, `L = 2 log₂ n + 3` bits for each number. -/
theorem encS_len {n D : ℕ} {σ : St} (h : Small n D σ) :
    (encS σ).length ≤ (8 * n + 4 * (n * D) + 6) * (2 * Nat.log2 n + 3) + 4 * n + n * D + 11 := by
  obtain ⟨T, Q⟩ := h
  generalize hL : 2 * Nat.log2 n + 3 = L
  have h0 := cQ_len T.sc
  have h1 := cL_len cQ (4 * L) σ.1.P fun a ha => hL ▸ cQ_len (T.aP a ha)
  have h2 := cL_len cQ (4 * L) σ.1.E fun a ha => hL ▸ cQ_len (T.aE a ha)
  have h3 : (cN.enc σ.2.toT.1).length ≤ 7 := (cN_len Q.tag).trans (by decide)
  have h4 := cN_len Q.i
  have h5 := cN_len Q.c
  have h6 := cL_len (cP cN cN) (2 * L) σ.2.toT.2.2.2.1 fun a ha => by
    have e1 := cN_len (Q.ar a ha).1
    have e2 := cN_len (Q.ar a ha).2
    simp only [cP, List.length_append]
    omega
  have h7 := cL_len cN L σ.2.toT.2.2.2.2 fun a ha => hL ▸ cN_len (Q.ab a ha)
  rw [hL] at h0 h4 h5
  have g1 := Nat.mul_le_mul_right (4 * L + 1) T.lP
  have g2 := Nat.mul_le_mul_right (4 * L + 1) T.lE
  have g3 := Nat.mul_le_mul_right (2 * L + 1) Q.lr
  have g4 := Nat.mul_le_mul_right (L + 1) Q.lb
  have e : (8 * n + 4 * (n * D) + 6) * L + 4 * n + n * D + 11 = 4 * L + (n * (4 * L + 1) + 1) +
      (n * D * (4 * L + 1) + 1) + 7 + L + L + (n * (2 * L + 1) + 1) + (2 * n * (L + 1) + 1) := by
    ring
  rw [e]
  simp only [encS, cS, cT, cP, List.length_append] at *
  omega

/-! ## Runs of the machine -/

variable {n : ℕ} {G : MapGraph n} {s : Fin n}

theorem port_lt {v u : Fin n} {p q : ℕ} (h : G.port v p = some (u, q)) :
    p < G.deg v ∧ q < G.deg u :=
  ⟨(G.exists_port _ _).1 (by rw [h]; rfl),
    (G.exists_port _ _).1 (by rw [G.inv _ _ _ _ h]; rfl)⟩

theorem port_ex {v : Fin n} {p : ℕ} (h : p < G.deg v) : ∃ u q, G.port v p = some (u, q) := by
  obtain ⟨⟨u, q⟩, h⟩ := Option.isSome_iff_exists.1 ((G.exists_port v p).2 h)
  exact ⟨u, q, h⟩

theorem port_deg (v : Fin n) : G.port v (G.deg v) = none := by
  cases h : G.port v (G.deg v) with
  | none => rfl
  | some e => exact absurd (port_lt (u := e.1) (q := e.2) h).1 (lt_irrefl _)

/-- A simple graph on `n` nodes has degrees below `n`. -/
theorem deg_lt (G : MapGraph n) (v : Fin n) : G.deg v < n := by
  have h : (Finset.range (G.deg v)).card ≤ (Finset.univ.erase v).card := by
    refine Finset.card_le_card_of_injOn (fun p => ((G.port v p).getD (v, 0)).1) ?_ ?_
    · intro p hp
      obtain ⟨u, q, h⟩ := port_ex (G := G) (v := v) (p := p) (by simpa using hp)
      simpa [h] using G.noLoop _ _ _ _ h
    · intro p hp p' hp' he
      obtain ⟨u, q, h⟩ := port_ex (G := G) (v := v) (p := p) (by simpa using hp)
      obtain ⟨u', q', h'⟩ := port_ex (G := G) (v := v) (p := p') (by simpa using hp')
      simp only [h, h', Option.getD_some] at he
      subst he
      exact G.simple _ _ _ _ _ _ h h'
  have h2 : (Finset.univ.erase v).card = n - 1 := by simp
  have := v.isLt
  rw [Finset.card_range] at h
  omega

/-- The view at `x` with the entry port `e`. -/
def vw (G : MapGraph n) (s x : Fin n) (e : Option ℕ) : SView := ⟨G.deg x, e, decide (x = s)⟩

/-- **`k` edge traversals of the machine** from one position to another, every memory on the way
in the class `S`. -/
inductive Go (G : MapGraph n) (s : Fin n) (S : St → Prop) :
    Fin n → Option ℕ → St → Fin n → Option ℕ → St → ℕ → Prop
  | refl (x e σ) : Go G s S x e σ x e σ 0
  | stay {x e σ σ' y e' σ'' k} (hm : mach σ (vw G s x e) = (σ', .move (G.deg x))) (hs : S σ')
      (h : Go G s S x e σ' y e' σ'' k) : Go G s S x e σ y e' σ'' k
  | move {x e σ σ' a z c y e' σ'' k} (hm : mach σ (vw G s x e) = (σ', .move a))
      (hp : G.port x a = some (z, c)) (hs : S σ')
      (h : Go G s S z (some c) σ' y e' σ'' k) : Go G s S x e σ y e' σ'' (k + 1)

theorem Go.trans {S : St → Prop} {x y z : Fin n} {e e' e'' : Option ℕ} {σ σ' σ'' : St} {k l : ℕ}
    (h : Go G s S x e σ y e' σ' k) (h' : Go G s S y e' σ' z e'' σ'' l) :
    Go G s S x e σ z e'' σ'' (l + k) := by
  induction h with
  | refl => exact h'
  | stay hm hs _ ih => exact .stay hm hs (ih h')
  | move hm hp hs _ ih => exact .move hm hp hs (ih h')

theorem act_enc (σ : St) (w : SView) :
    bfs.act (encS σ) w = (encS (mach σ w).1, (mach σ w).2) := by
  show (encS (mach (decS (encS σ)) w).1, _) = _
  rw [decS_encS]

theorem run_succ {t : ℕ} {x : Fin n} {e : Option ℕ} {σ : St} {mv pk : ℕ}
    (h : run true G s bfs t = ⟨x, e, encS σ, mv, pk, none⟩) :
    run true G s bfs (t + 1) = apply G ⟨x, e, encS σ, mv, pk, none⟩
      (encS (mach σ (vw G s x e)).1, (mach σ (vw G s x e)).2) := by
  show step true G s bfs (run true G s bfs t) = _
  rw [h, ← act_enc]
  rfl

/-- The machine is what the encoded agent does; the memory stays below `B`. -/
theorem Go.sim {S : St → Prop} {B : ℕ} (hB : ∀ σ, S σ → (encS σ).length ≤ B) {x y : Fin n}
    {e e' : Option ℕ} {σ σ' : St} {k : ℕ} (h : Go G s S x e σ y e' σ' k) :
    ∀ {t mv pk : ℕ}, run true G s bfs t = ⟨x, e, encS σ, mv, pk, none⟩ → pk ≤ B →
      ∃ t' pk', run true G s bfs t' = ⟨y, e', encS σ', mv + k, pk', none⟩ ∧ pk' ≤ B := by
  induction h with
  | refl => exact fun h hp => ⟨_, _, h, hp⟩
  | @stay x e σ σ' y e' σ'' k hm hs _ ih =>
    intro t mv pk h hp
    have h1 := run_succ h
    rw [hm] at h1
    simp only [apply, port_deg] at h1
    exact ih h1 (max_le hp (hB _ hs))
  | @move x e σ σ' a z c y e' σ'' k hm hport hs _ ih =>
    intro t mv pk h hp
    have h1 := run_succ h
    rw [hm] at h1
    simp only [apply, hport] at h1
    obtain ⟨t', pk', h2, h3⟩ := ih h1 (max_le hp (hB _ hs))
    exact ⟨t', pk', by rw [h2]; congr 1; omega, h3⟩

/-! ## Labelled paths -/

/-- `l` is the sequence of labels `Λ(P)` (both ends of each edge, p. 122) of a path from `x` to
`y`. -/
def Path (G : MapGraph n) : Fin n → List (ℕ × ℕ) → Fin n → Prop
  | x, [], y => x = y
  | x, a :: l, y => ∃ z, G.port x a.1 = some (z, a.2) ∧ Path G z l y

theorem Path.append {l l' : List (ℕ × ℕ)} {x y z : Fin n} (h : Path G x l y)
    (h' : Path G y l' z) : Path G x (l ++ l') z := by
  induction l generalizing x with
  | nil => cases h; exact h'
  | cons a l ih => obtain ⟨u, h1, h2⟩ := h; exact ⟨u, h1, ih h2⟩

theorem Path.rev {l : List (ℕ × ℕ)} {x y : Fin n} (h : Path G x l y) :
    Path G y (l.reverse.map Prod.swap) x := by
  induction l generalizing x with
  | nil => cases h; rfl
  | cons a l ih =>
    obtain ⟨u, h1, h2⟩ := h
    rw [List.reverse_cons, List.map_append]
    exact (ih h2).append ⟨x, G.inv _ _ _ _ h1, rfl⟩

theorem Path.det {l : List (ℕ × ℕ)} {x y y' : Fin n} (h : Path G x l y) (h' : Path G x l y') :
    y = y' := by
  induction l generalizing x with
  | nil => cases h; exact h'
  | cons a l ih =>
    obtain ⟨u, h1, h2⟩ := h
    obtain ⟨u', h1', h2'⟩ := h'
    rw [h1] at h1'
    cases h1'
    exact ih h2 h2'

/-- **A root path identifies its node** (p. 130). -/
theorem Path.start_unique {l : List (ℕ × ℕ)} {x x' y : Fin n} (h : Path G x l y)
    (h' : Path G x' l y) : x = x' := h.rev.det h'.rev

theorem Path.lt {l : List (ℕ × ℕ)} {x y : Fin n} (h : Path G x l y) :
    ∀ a ∈ l, a.1 ≤ n ∧ a.2 ≤ n := by
  induction l generalizing x with
  | nil => simp
  | cons a l ih =>
    obtain ⟨u, h1, h2⟩ := h
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · have := port_lt h1
      have := deg_lt G x
      have := deg_lt G u
      omega
    · exact ih h2 b hb

theorem fst_le {l : List (ℕ × ℕ)} (h : ∀ a ∈ l, a.1 ≤ n ∧ a.2 ≤ n) :
    ∀ a ∈ l.map Prod.fst, a ≤ n := by
  intro a ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
  exact (h b hb).1

/-! ## The walks of the machine -/

theorem goto_go {S : St → Prop} {τ : Tab} (hS : ∀ ph : Ph, PSmall n ph.toT → S (τ, ph))
    {l : List (ℕ × ℕ)} {x y : Fin n} (h : Path G x l y) (hl : l.length ≤ 2 * n) (e : Option ℕ) :
    ∃ e', Go G s S x e (τ, .goto (l.map Prod.fst)) y e' (τ, .goto []) l.length := by
  induction l generalizing x e with
  | nil => cases h; exact ⟨e, .refl _ _ _⟩
  | cons a l ih =>
    obtain ⟨u, h1, h2⟩ := h
    simp only [List.length_cons] at hl
    obtain ⟨e', h3⟩ := ih h2 (by omega) (some a.2)
    refine ⟨e', .move rfl h1 (hS _ ⟨by simp [Ph.toT], by simp [Ph.toT], by simp [Ph.toT],
      by simp [Ph.toT], by simp [Ph.toT], ?_, fst_le h2.lt⟩) h3⟩
    simp only [Ph.toT, List.length_map]; omega

theorem undo_go {S : St → Prop} {τ : Tab} (hS : ∀ ph : Ph, PSmall n ph.toT → S (τ, ph)) {i : ℕ}
    (hi : i ≤ n) {l : List (ℕ × ℕ)} {x y : Fin n} (h : Path G x l y) (hl : l.length ≤ 2 * n)
    (e : Option ℕ) :
    ∃ e', Go G s S x e (τ, .undo i (l.map Prod.fst)) y e' (τ, .undo i []) l.length := by
  induction l generalizing x e with
  | nil => cases h; exact ⟨e, .refl _ _ _⟩
  | cons a l ih =>
    obtain ⟨u, h1, h2⟩ := h
    simp only [List.length_cons] at hl
    obtain ⟨e', h3⟩ := ih h2 (by omega) (some a.2)
    refine ⟨e', .move rfl h1 (hS _ ⟨by simp [Ph.toT], by exact hi, by simp [Ph.toT],
      by simp [Ph.toT], by simp [Ph.toT], ?_, fst_le h2.lt⟩) h3⟩
    simp only [Ph.toT, List.length_map]; omega

/-- **One test**: from `y`, follow the labels `r`; `l` is the way back to `x`.  The marked start
is reached exactly when `r` is a path from `y` to it; otherwise the agent returns to `x`. -/
theorem test_go {S : St → Prop} {τ : Tab} (hS : ∀ ph : Ph, PSmall n ph.toT → S (τ, ph)) {i : ℕ}
    (hi : i ≤ n) {x : Fin n} : ∀ {r l : List (ℕ × ℕ)} {y : Fin n}, Path G y l x →
    (∀ a ∈ r, a.1 ≤ n ∧ a.2 ≤ n) → r.length ≤ n → r.length + l.length ≤ 2 * n →
    ∀ e : Option ℕ,
      (Path G y r s ∧ ∃ e' b, PSmall n (Ph.test i [] b).toT ∧
        Go G s S y e (τ, .test i r (l.map Prod.fst)) s e' (τ, .test i [] b) r.length) ∨
      (¬ Path G y r s ∧ ∃ e' k, k ≤ 2 * r.length + l.length ∧
        Go G s S y e (τ, .test i r (l.map Prod.fst)) x e' (τ, .undo i []) k) := by
  intro r
  induction r with
  | nil =>
    intro l y hl _ _ hn e
    have hb : (l.map Prod.fst).length ≤ 2 * n := by simpa using hn
    by_cases hy : y = s
    · subst hy
      exact .inl ⟨rfl, e, _, ⟨by simp [Ph.toT], hi, by simp [Ph.toT], by simp [Ph.toT],
        by simp [Ph.toT], hb, fst_le hl.lt⟩, .refl _ _ _⟩
    · obtain ⟨e', h⟩ := undo_go (s := s) hS hi hl (by simpa using hn) e
      refine .inr ⟨hy, e', _, by simp, .stay ?_ (hS _ ⟨by simp [Ph.toT], by exact hi,
        by simp [Ph.toT], by simp [Ph.toT], by simp [Ph.toT], by exact hb, by exact fst_le hl.lt⟩) h⟩
      simp [mach, vw, hy]
  | cons a r ih =>
    intro l y hl hr hrn hn e
    obtain ⟨a, c⟩ := a
    simp only [List.length_cons] at hrn hn
    have hb : (l.map Prod.fst).length ≤ 2 * n := by rw [List.length_map]; omega
    have hr' : ∀ a ∈ r, a.1 ≤ n ∧ a.2 ≤ n := fun b hb => hr b (List.mem_cons_of_mem _ hb)
    have hc : c ≤ n := (hr (a, c) (by simp)).2
    by_cases ha : a < G.deg y
    · obtain ⟨z, d, hz⟩ := port_ex ha
      have hl' : Path G z ((d, a) :: l) x := ⟨y, G.inv _ _ _ _ hz, hl⟩
      have hb' : (((d, a) :: l).map Prod.fst).length ≤ 2 * n := by
        rw [List.length_map, List.length_cons]; omega
      have m1 : mach (τ, .test i ((a, c) :: r) (l.map Prod.fst)) (vw G s y e)
          = ((τ, .arr i c r (l.map Prod.fst)), .move a) := by simp [mach, vw, ha]
      have s1 : S (τ, .arr i c r (l.map Prod.fst)) := hS _ ⟨by simp [Ph.toT], hi, hc,
        by simp only [Ph.toT]; omega, hr', hb, fst_le hl.lt⟩
      by_cases hd : d = c
      · subst hd
        have m2 : mach (τ, .arr i d r (l.map Prod.fst)) (vw G s z (some d))
            = ((τ, .test i r (((d, a) :: l).map Prod.fst)), .move (G.deg z)) := by
          simp [mach, vw]
        have s2 : S (τ, .test i r (((d, a) :: l).map Prod.fst)) := hS _ ⟨by simp [Ph.toT], hi,
          by simp [Ph.toT], by simp only [Ph.toT]; omega, hr', hb', fst_le hl'.lt⟩
        rcases ih hl' hr' (by omega) (by rw [List.length_cons]; omega) (some d) with
          ⟨h1, e', b, h2, h3⟩ | ⟨h1, e', k, h2, h3⟩
        · exact .inl ⟨⟨z, hz, h1⟩, e', b, h2, .move m1 hz s1 (.stay m2 s2 h3)⟩
        · refine .inr ⟨?_, e', k + 1, ?_, .move m1 hz s1 (.stay m2 s2 h3)⟩
          · rintro ⟨z', hz', h4⟩
            rw [hz] at hz'
            cases hz'
            exact h1 h4
          · simp only [List.length_cons] at h2 ⊢; omega
      · obtain ⟨e', h⟩ := undo_go (s := s) hS hi hl' (by rw [List.length_cons]; omega) (some d)
        have m2 : mach (τ, .arr i c r (l.map Prod.fst)) (vw G s z (some d))
            = ((τ, .undo i (((d, a) :: l).map Prod.fst)), .move (G.deg z)) := by
          simp [mach, vw, hd]
        have s2 : S (τ, .undo i (((d, a) :: l).map Prod.fst)) := hS _ ⟨by simp [Ph.toT], hi,
          by simp [Ph.toT], by simp [Ph.toT], by simp [Ph.toT], hb', fst_le hl'.lt⟩
        refine .inr ⟨?_, e', _, ?_, .move m1 hz s1 (.stay m2 s2 h)⟩
        · rintro ⟨z', hz', h4⟩
          rw [hz] at hz'
          cases hz'
          exact hd rfl
        · simp only [List.length_cons]; omega
    · obtain ⟨e', h⟩ := undo_go (s := s) hS hi hl (by omega) e
      refine .inr ⟨?_, e', _, ?_, .stay ?_ (hS _ ⟨by simp [Ph.toT], by exact hi,
        by simp [Ph.toT], by simp [Ph.toT], by simp [Ph.toT], by exact hb, by exact fst_le hl.lt⟩) h⟩
      · rintro ⟨z', hz', h4⟩
        exact ha (port_lt hz').1
      · omega
      · simp [mach, vw, ha]

/-! ## The stored tables describe a part of the graph -/

/-- The node of `G` that has the number `i`. -/
def nd (G : MapGraph n) (s : Fin n) : List Quad → ℕ → Fin n
  | [], _ => s
  | t :: P, i => if i = P.length + 1 then ((G.port (nd G s P t.1) t.2.1).getD (s, 0)).1
      else nd G s P i

theorem nd_zero (P : List Quad) : nd G s P 0 = s := by
  induction P with
  | nil => rfl
  | cons t P ih => rw [nd, ite_eq_right (by omega), ih]

theorem nd_old {P : List Quad} {i : ℕ} (t : Quad) (h : i ≤ P.length) :
    nd G s (t :: P) i = nd G s P i := by rw [nd, ite_eq_right (by omega)]

theorem up_old {P : List Quad} {i : ℕ} (t : Quad) (h : i ≤ P.length) :
    up (t :: P) i = up P i := by rw [up, ite_eq_right (by omega)]

theorem up_len (P : List Quad) (i : ℕ) : (up P i).length ≤ P.length := by
  induction P generalizing i with
  | nil => simp [up]
  | cons t P ih =>
    rw [up]
    split
    · simpa using ih _
    · exact (ih _).trans (by simp)

/-- The stored edges are edges of `G` between numbered nodes. -/
def Snd (G : MapGraph n) (r : ℕ → Fin n) (K : ℕ) (E : List Quad) : Prop :=
  ∀ e ∈ E, e.1 ≤ K ∧ e.2.2.1 ≤ K ∧ G.port (r e.1) e.2.1 = some (r e.2.2.1, e.2.2.2)

theorem darts_len (E : List Quad) : (darts E).length = 2 * E.length := by
  induction E with
  | nil => rfl
  | cons e E ih => simp only [darts, List.length_cons, ih]; omega

theorem darts_spec {r : ℕ → Fin n} {K : ℕ} {E : List Quad} (h : Snd G r K E) {i a : ℕ}
    (hi : (i, a) ∈ darts E) :
    i ≤ K ∧ ∃ j b, j ≤ K ∧ G.port (r i) a = some (r j, b) ∧ (j, b) ∈ darts E := by
  induction E with
  | nil => simp [darts] at hi
  | cons e E ih =>
    obtain ⟨h1, h2, h3⟩ := h e (by simp)
    simp only [darts, List.mem_cons, Prod.mk.injEq] at hi
    rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hi
    · exact ⟨h1, _, _, h2, h3, by simp [darts]⟩
    · exact ⟨h2, _, _, h1, G.inv _ _ _ _ h3, by simp [darts]⟩
    · obtain ⟨g1, j, b, g2, g3, g4⟩ := ih (fun e he => h e (List.mem_cons_of_mem _ he)) hi
      exact ⟨g1, j, b, g2, g3, by simp [darts, g4]⟩

theorem look_spec {r : ℕ → Fin n} {K : ℕ} {E : List Quad} (h : Snd G r K E) {i a : ℕ} :
    (∀ j b, look E i a = some (j, b) → i ≤ K ∧ j ≤ K ∧ G.port (r i) a = some (r j, b)) ∧
    (look E i a = none → (i, a) ∉ darts E) := by
  induction E with
  | nil => simp [look, darts]
  | cons e E ih =>
    obtain ⟨h1, h2, h3⟩ := h e (by simp)
    have ih := ih fun e he => h e (List.mem_cons_of_mem _ he)
    rw [look]
    split_ifs with g1 g2
    · simp only [Prod.mk.injEq] at g1
      obtain ⟨rfl, rfl⟩ := g1
      refine ⟨fun j b hj => ?_, by simp⟩
      cases hj
      exact ⟨h1, h2, h3⟩
    · simp only [Prod.mk.injEq] at g2
      obtain ⟨rfl, rfl⟩ := g2
      refine ⟨fun j b hj => ?_, by simp⟩
      cases hj
      exact ⟨h2, h1, G.inv _ _ _ _ h3⟩
    · refine ⟨ih.1, fun hn => ?_⟩
      simp only [darts, List.mem_cons, not_or]
      exact ⟨g1, g2, ih.2 hn⟩

/-- **The invariant**: the tables are a partial copy of `G`; the nodes before `v`, and the ports
before `p` at `v`, are explored. -/
structure Inv (G : MapGraph n) (s : Fin n) (d0 : ℕ) (P E : List Quad) (v p : ℕ) : Prop where
  hd0 : d0 ≤ n
  path : ∀ i ≤ P.length, Path G (nd G s P i) (up P i) s
  inj : ∀ i ≤ P.length, ∀ j ≤ P.length, nd G s P i = nd G s P j → i = j
  deg : ∀ i ≤ P.length, degOf d0 P i = G.deg (nd G s P i)
  small : ∀ t ∈ P, QLe n t
  snd : Snd G (nd G s P) P.length E
  nodup : (darts E).Nodup
  hv : v ≤ P.length
  hp : p ≤ G.deg (nd G s P v)
  done : ∀ i ≤ P.length, ∀ a < G.deg (nd G s P i), i < v ∨ i = v ∧ a < p → (i, a) ∈ darts E

variable {d0 v p : ℕ} {P E : List Quad}

theorem Inv.lt (I : Inv G s d0 P E v p) : P.length < n := by
  have := Finset.card_le_card_of_injOn (s := Finset.range (P.length + 1)) (t := Finset.univ)
    (nd G s P) (by simp) (by
      intro i hi j hj h
      simp only [Finset.coe_range, Set.mem_Iio] at hi hj
      exact I.inj i (by omega) j (by omega) h)
  simpa using this

/-- Each stored edge uses two ports of the graph. -/
theorem Inv.count (I : Inv G s d0 P E v p) : 2 * E.length ≤ ∑ x, G.deg x := by
  rw [← darts_len, ← List.toFinset_card_of_nodup I.nodup]
  have : (∑ x, G.deg x) = (Finset.univ.sigma fun x => Finset.range (G.deg x)).card := by
    simp [Finset.card_sigma]
  rw [this]
  refine Finset.card_le_card_of_injOn (fun a => ⟨nd G s P a.1, a.2⟩) ?_ ?_
  · intro a ha
    simp only [List.coe_toFinset, Set.mem_ofPred_eq] at ha
    obtain ⟨-, j, b, -, h, -⟩ := darts_spec I.snd (i := a.1) (a := a.2) ha
    simpa using (port_lt h).1
  · intro a ha b hb h
    simp only [List.coe_toFinset, Set.mem_ofPred_eq] at ha hb
    have h1 := (darts_spec I.snd (i := a.1) (a := a.2) ha).1
    have h2 := (darts_spec I.snd (i := b.1) (a := b.2) hb).1
    simp only [Sigma.mk.injEq, heq_eq_eq] at h
    exact Prod.ext (I.inj _ h1 _ h2 h.1) h.2

theorem Inv.tsmall (I : Inv G s d0 P E v p) {D q : ℕ} (hD : ∀ x, G.deg x ≤ D) (hq : q ≤ n) :
    TSmall n D ⟨d0, P, E, v, p, q⟩ := by
  have h1 := I.lt
  have h2 := I.hv
  have h3 := I.hp
  have h4 := deg_lt G (nd G s P v)
  refine ⟨⟨I.hd0, ?_, ?_, hq⟩, h1.le, I.small, ?_, ?_⟩
  · show v ≤ n; omega
  · show p ≤ n; omega
  · have h5 := I.count
    have h6 : ∑ x, G.deg x ≤ n * D := by
      simpa using Finset.sum_le_card_nsmul Finset.univ G.deg D fun x _ => hD x
    show E.length ≤ n * D
    omega
  · intro e he
    obtain ⟨g1, g2, g3⟩ := I.snd e he
    have g4 := port_lt g3
    have g5 := deg_lt G (nd G s P e.1)
    have g6 := deg_lt G (nd G s P e.2.2.1)
    exact ⟨by omega, by omega, by omega, by omega⟩

/-- An unexplored port leads to an edge whose far end is unexplored too. -/
theorem Inv.fresh (I : Inv G s d0 P E v p) (hn : (v, p) ∉ darts E) {j q : ℕ} 
    (h : G.port (nd G s P v) p = some (nd G s P j, q)) : (j, q) ∉ darts E := by
  intro hm
  obtain ⟨-, i, b, hi, h1, h2⟩ := darts_spec I.snd hm
  rw [G.inv _ _ _ _ h] at h1
  simp only [Option.some.injEq, Prod.mk.injEq] at h1
  have := I.inj _ I.hv _ hi h1.1
  rw [← this, ← h1.2] at h2
  exact hn h2

/-- **The start need not be tested**: `ROOT_PATHS` of Algorithm 2 has no path for the start, and
an unexplored port never leads to it.  The start is processed first, so its edges are explored at
both ends before any other node is processed; and the graph has no loop. -/
theorem Inv.not_start (I : Inv G s d0 P E v p) (hn : (v, p) ∉ darts E) {x : Fin n} {q : ℕ}
    (h : G.port (nd G s P v) p = some (x, q)) : x ≠ s := by
  rintro rfl
  have h0 : nd G x P 0 = x := nd_zero P
  rcases Nat.eq_zero_or_pos v with hv | hv
  · exact G.noLoop _ _ _ _ h (by rw [hv, h0])
  · refine I.fresh hn (by rw [h0]; exact h) (I.done 0 (Nat.zero_le _) q ?_ (.inl hv))
    rw [h0]
    exact (port_lt h).2

/-- A cross-edge is added. -/
theorem Inv.cross (I : Inv G s d0 P E v p) (hn : (v, p) ∉ darts E) {j q : ℕ} (hj : j ≤ P.length)
    (h : G.port (nd G s P v) p = some (nd G s P j, q)) :
    Inv G s d0 P ((v, p, j, q) :: E) v (p + 1) where
  hd0 := I.hd0
  path := I.path
  inj := I.inj
  deg := I.deg
  small := I.small
  snd := by
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · exact ⟨I.hv, hj, h⟩
    · exact I.snd e he
  nodup := by
    simp only [darts, List.nodup_cons, List.mem_cons, not_or]
    refine ⟨⟨?_, hn⟩, I.fresh hn h, I.nodup⟩
    intro he
    simp only [Prod.mk.injEq] at he
    exact G.noLoop _ _ _ _ h (by rw [he.1])
  hv := I.hv
  hp := (port_lt h).1
  done := by
    intro i hi a ha h'
    simp only [darts, List.mem_cons]
    by_cases he : i = v ∧ a = p
    · exact .inl (by rw [he.1, he.2])
    · exact .inr (.inr (I.done i hi a ha (by omega)))

/-- A new node is added, with its tree edge. -/
theorem Inv.tree (I : Inv G s d0 P E v p) (hn : (v, p) ∉ darts E) {x : Fin n} {q : ℕ}
    (h : G.port (nd G s P v) p = some (x, q)) (hx : ∀ j ≤ P.length, nd G s P j ≠ x) :
    Inv G s d0 ((v, p, q, G.deg x) :: P) ((v, p, P.length + 1, q) :: E) v (p + 1) := by
  have hnew : nd G s ((v, p, q, G.deg x) :: P) (P.length + 1) = x := by
    rw [nd, ite_eq_left rfl]
    show ((G.port (nd G s P v) p).getD (s, 0)).1 = x
    rw [h]; rfl
  have hold : ∀ i ≤ P.length, nd G s ((v, p, q, G.deg x) :: P) i = nd G s P i :=
    fun i hi => nd_old _ hi
  have hlen : ((v, p, q, G.deg x) :: P).length = P.length + 1 := rfl
  have hc : ∀ i ≤ P.length + 1, i ≤ P.length ∨ i = P.length + 1 := fun i hi => by omega
  have hsnd : Snd G (nd G s ((v, p, q, G.deg x) :: P)) (P.length + 1) E := by
    intro e he
    obtain ⟨g1, g2, g3⟩ := I.snd e he
    rw [hold _ g1, hold _ g2]
    exact ⟨by omega, by omega, g3⟩
  have hv := I.hv
  refine ⟨I.hd0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rcases hc i hi with hi | rfl
    · rw [hold i hi, up_old _ hi]; exact I.path i hi
    · rw [hnew, up, ite_eq_left rfl]
      exact ⟨_, G.inv _ _ _ _ h, I.path v hv⟩
  · intro i hi j hj he
    rcases hc i hi with hi | rfl <;> rcases hc j hj with hj | rfl
    · rw [hold i hi, hold j hj] at he; exact I.inj i hi j hj he
    · rw [hold i hi, hnew] at he; exact absurd he (hx i hi)
    · rw [hold j hj, hnew] at he; exact absurd he.symm (hx j hj)
    · rfl
  · intro i hi
    rcases hc i hi with hi | rfl
    · rw [hold i hi, degOf, ite_eq_right (by omega)]; exact I.deg i hi
    · rw [hnew, degOf, ite_eq_left rfl]
  · intro t ht
    rcases List.mem_cons.1 ht with rfl | ht
    · have g1 := port_lt h
      have g2 := deg_lt G x
      have g3 := deg_lt G (nd G s P v)
      have g4 := I.lt
      refine ⟨?_, ?_, ?_, ?_⟩
      · show v ≤ n; omega
      · show p ≤ n; omega
      · show q ≤ n; omega
      · exact g2.le
    · exact I.small t ht
  · intro e he
    rcases List.mem_cons.1 he with rfl | he
    · refine ⟨by rw [hlen]; exact Nat.le_succ_of_le hv, le_refl _, ?_⟩
      show G.port (nd G s _ v) p = some (nd G s _ (P.length + 1), q)
      rw [hnew, hold v hv]; exact h
    · exact hsnd e he
  · simp only [darts, List.nodup_cons, List.mem_cons, not_or, Prod.mk.injEq]
    refine ⟨⟨by omega, hn⟩, ?_, I.nodup⟩
    intro hm
    have := (darts_spec I.snd hm).1
    omega
  · rw [hlen]; omega
  · rw [hold v hv]; exact (port_lt h).1
  · intro i hi a ha h'
    simp only [darts, List.mem_cons]
    have hi' : i ≤ P.length := by omega
    rw [hold i hi'] at ha
    by_cases he : i = v ∧ a = p
    · exact .inl (by rw [he.1, he.2])
    · exact .inr (.inr (I.done i hi' a ha (by omega)))

/-! ## The loop -/

/-- **The tests at the far end `x` of a new edge**: the root paths of the nodes `i + 1, …` in
turn.  They find the number of `x`, or show that `x` is new. -/
theorem probe_go {S : St → Prop} {τ : Tab} (hS : ∀ ph : Ph, PSmall n ph.toT → S (τ, ph))
    (hP : ∀ i ≤ τ.P.length, Path G (nd G s τ.P i) (up τ.P i) s) (hK : τ.P.length < n)
    {x : Fin n} : ∀ (d i : ℕ), i + d = τ.P.length → (∀ j ≤ i, nd G s τ.P j ≠ x) →
    ∀ e : Option ℕ,
      (∃ j e' b k, j ≤ τ.P.length ∧ nd G s τ.P j = x ∧ k + τ.P.length ≤ d * (2 * τ.P.length) ∧
        Go G s S x e (τ, .undo i []) s e' (τ, .test j [] b) k) ∨
      ((∀ j ≤ τ.P.length, nd G s τ.P j ≠ x) ∧ ∃ e' k, k ≤ d * (2 * τ.P.length) ∧
        Go G s S x e (τ, .undo i []) x e' (τ, .undo τ.P.length []) k) := by
  intro d
  induction d with
  | zero =>
    intro i hi hx e
    have : i = τ.P.length := by omega
    subst this
    exact .inr ⟨hx, e, 0, Nat.zero_le _, .refl _ _ _⟩
  | succ d ih =>
    intro i hi hx e
    have hi1 : i + 1 ≤ τ.P.length := by omega
    have hu := up_len τ.P (i + 1)
    have hlt := (hP _ hi1).lt
    have m1 : mach (τ, .undo i []) (vw G s x e)
        = ((τ, .test (i + 1) (up τ.P (i + 1)) []), .move (G.deg x)) := by
      have : i < τ.P.length := by omega
      simp [mach, vw, this]
    have s1 : S (τ, .test (i + 1) (up τ.P (i + 1)) []) := hS _ ⟨by simp [Ph.toT],
      by simp only [Ph.toT]; omega, by simp [Ph.toT], by simp only [Ph.toT]; omega, hlt,
      by simp [Ph.toT], by simp [Ph.toT]⟩
    have he : (d + 1) * (2 * τ.P.length) = d * (2 * τ.P.length) + 2 * τ.P.length := by ring
    rw [he]
    rcases test_go (s := s) (x := x) (l := []) hS (i := i + 1) (by omega) rfl hlt (by omega)
      (by simp only [List.length_nil]; omega) e with ⟨h1, e', b, -, h3⟩ | ⟨h1, e', k, h2, h3⟩
    · exact .inl ⟨i + 1, e', b, _, hi1, (hP _ hi1).start_unique h1, by omega, .stay m1 s1 h3⟩
    · have hx' : ∀ j ≤ i + 1, nd G s τ.P j ≠ x := by
        intro j hj
        rcases Nat.lt_or_ge i j with hij | hij
        · have : j = i + 1 := by omega
          subst this
          rintro rfl
          exact h1 (hP _ hi1)
        · exact hx j hij
      simp only [List.length_nil] at h2
      rcases ih (i + 1) (by omega) hx' e' with ⟨j, e2, b, k2, g1, g2, g3, g4⟩ | ⟨g1, e2, k2, g3, g4⟩
      · exact .inl ⟨j, e2, b, _, g1, g2, by omega, .stay m1 s1 (h3.trans g4)⟩
      · exact .inr ⟨g1, e2, _, by omega, .stay m1 s1 (h3.trans g4)⟩

/-- The cost charged to one edge. -/
def cost (n : ℕ) : ℕ := 2 * (n - 1) ^ 2 + 2

theorem small_goto {l : List (ℕ × ℕ)} {x y : Fin n} (h : Path G x l y) (hl : l.length ≤ 2 * n) :
    PSmall n (Ph.goto (l.map Prod.fst)).toT :=
  ⟨by simp [Ph.toT], by simp [Ph.toT], by simp [Ph.toT], by simp [Ph.toT], by simp [Ph.toT],
    by simpa [Ph.toT] using hl, fst_le h.lt⟩

theorem small_nil : PSmall n (Ph.goto []).toT :=
  ⟨by simp [Ph.toT], by simp [Ph.toT], by simp [Ph.toT], by simp [Ph.toT], by simp [Ph.toT],
    by simp [Ph.toT], by simp [Ph.toT]⟩

/-- **One round of the loop**: skip an explored port, explore an edge, or go to the next node. -/
theorem iter {D q : ℕ} (hD : ∀ x, G.deg x ≤ D) (hq : q ≤ n) (I : Inv G s d0 P E v p)
    (hgo : p < G.deg (nd G s P v) ∨ v < P.length) (e : Option ℕ) :
    ∃ P' E' v' p' q' e' k, Inv G s d0 P' E' v' p' ∧ q' ≤ n ∧
      (n - v') * (n + 1) + (n - p') < (n - v) * (n + 1) + (n - p) ∧
      k + (E.length * cost n + v * (2 * (n - 1))) ≤ E'.length * cost n + v' * (2 * (n - 1)) ∧
      Go G s (Small n D) (nd G s P v) e (⟨d0, P, E, v, p, q⟩, .goto [])
        (nd G s P' v') e' (⟨d0, P', E', v', p', q'⟩, .goto []) k := by
  have hK := I.lt
  have hv := I.hv
  have hdeg := deg_lt G (nd G s P v)
  have hdown : ∀ i ≤ P.length, Path G s ((up P i).reverse.map Prod.swap) (nd G s P i) :=
    fun i hi => (I.path i hi).rev
  have hdl : ∀ i, ((up P i).reverse.map Prod.swap).length ≤ P.length := fun i => by
    simpa using up_len P i
  by_cases hp : p < G.deg (nd G s P v)
  · by_cases hk : (v, p) ∈ darts E
    · -- an explored port
      have I' : Inv G s d0 P E v (p + 1) := ⟨I.hd0, I.path, I.inj, I.deg, I.small, I.snd, I.nodup,
        I.hv, hp, fun i hi a ha h => by
          by_cases he : i = v ∧ a = p
          · rw [he.1, he.2]; exact hk
          · exact I.done i hi a ha (by omega)⟩
      refine ⟨P, E, v, p + 1, q, e, 0, I', hq, by omega, by omega,
        .stay ?_ ⟨I'.tsmall hD hq, small_nil⟩ (.refl _ _ _)⟩
      simp [mach, vw, hp, hk]
    · -- a new edge
      obtain ⟨x, q', hx⟩ := port_ex hp
      have hq' : q' ≤ n := by
        have := (port_lt hx).2
        have := deg_lt G x
        omega
      have hns := I.not_start hk hx
      have T := I.tsmall hD hq
      have T' := I.tsmall hD hq'
      have m1 : mach (⟨d0, P, E, v, p, q⟩, .goto []) (vw G s (nd G s P v) e)
          = ((⟨d0, P, E, v, p, q⟩, .cross), .move p) := by simp [mach, vw, hp, hk]
      have s1 : Small n D (⟨d0, P, E, v, p, q⟩, .cross) :=
        ⟨T, by simp [Ph.toT], by simp [Ph.toT], by simp [Ph.toT], by simp [Ph.toT],
          by simp [Ph.toT], by simp [Ph.toT], by simp [Ph.toT]⟩
      have m2 : mach (⟨d0, P, E, v, p, q⟩, .cross) (vw G s x (some q'))
          = ((⟨d0, P, E, v, p, q'⟩, .undo 0 []), .move (G.deg x)) := rfl
      have s2 : Small n D (⟨d0, P, E, v, p, q'⟩, .undo 0 []) :=
        ⟨T', by simp [Ph.toT], by simp [Ph.toT], by simp [Ph.toT], by simp [Ph.toT],
          by simp [Ph.toT], by simp [Ph.toT], by simp [Ph.toT]⟩
      have hsq : P.length * (2 * P.length) ≤ 2 * (n - 1) ^ 2 := by
        have h1 : P.length ≤ n - 1 := by omega
        calc P.length * (2 * P.length) ≤ (n - 1) * (2 * (n - 1)) :=
              Nat.mul_le_mul h1 (Nat.mul_le_mul_left 2 h1)
          _ = 2 * (n - 1) ^ 2 := by ring
      rcases probe_go (s := s) (x := x) (S := Small n D) (τ := ⟨d0, P, E, v, p, q'⟩)
        (fun ph h => ⟨T', h⟩) I.path hK P.length 0 (Nat.zero_add _)
        (fun j hj => by
          have : j = 0 := by omega
          subst this
          rw [nd_zero]
          exact hns.symm) (some q') with ⟨j, e2, b, k, g1, g2, g3, g4⟩ | ⟨g1, e2, k, g3, g4⟩
      · -- the far end is the known node `j`
        simp only at g1 g2 g3 g4
        subst g2
        have I' := I.cross hk g1 hx
        have T2 := I'.tsmall hD hq'
        obtain ⟨e3, g5⟩ := goto_go (s := s) (S := Small n D) (fun ph h => ⟨T2, h⟩) (hdown v hv)
          ((hdl v).trans (by omega)) e2
        have m3 : mach (⟨d0, P, E, v, p, q'⟩, .test j [] b) (vw G s s e2)
            = ((⟨d0, P, (v, p, j, q') :: E, v, p + 1, q'⟩, .goto (downPorts P v)),
              .move (G.deg s)) := by simp [mach, vw]
        have g6 := Go.move m1 hx s1 (.stay m2 s2 (g4.trans (.stay m3
          ⟨T2, small_goto (hdown v hv) ((hdl v).trans (by omega))⟩ g5)))
        refine ⟨P, _, v, p + 1, q', e3, _, I', hq', by omega, ?_, g6⟩
        have := hdl v
        simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
        have hc : cost n = 2 * (n - 1) ^ 2 + 2 := rfl
        omega
      · -- the far end is new
        simp only at g1 g3 g4
        have I' := I.tree hk hx g1
        have T2 := I'.tsmall hD hq'
        have hback : nd G s ((v, p, q', G.deg x) :: P) v = nd G s P v := nd_old _ hv
        have m3 : mach (⟨d0, P, E, v, p, q'⟩, .undo P.length []) (vw G s x e2)
            = ((⟨d0, (v, p, q', G.deg x) :: P, (v, p, P.length + 1, q') :: E, v, p + 1, q'⟩,
              .goto []), .move q') := by simp [mach, vw]
        have g6 := Go.move m1 hx s1 (.stay m2 s2 (g4.trans (.move m3 (G.inv _ _ _ _ hx)
          ⟨T2, small_nil⟩ (.refl _ _ _))))
        refine ⟨_, _, v, p + 1, q', some p, _, I', hq', by omega, ?_, by rw [hback]; exact g6⟩
        simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
        have hc : cost n = 2 * (n - 1) ^ 2 + 2 := rfl
        omega
  · -- the next node of the queue
    have hv' : v < P.length := hgo.resolve_left hp
    have I' : Inv G s d0 P E (v + 1) 0 := ⟨I.hd0, I.path, I.inj, I.deg, I.small, I.snd, I.nodup,
      hv', Nat.zero_le _, fun i hi a ha h => by
        refine I.done i hi a ha ?_
        rcases Nat.lt_or_ge i v with h1 | h1
        · exact .inl h1
        · have : i = v := by omega
          subst this
          exact .inr ⟨rfl, by omega⟩⟩
    have T := I'.tsmall hD hq
    have hw := (I.path v hv).append (hdown (v + 1) hv')
    have hwl : (up P v ++ (up P (v + 1)).reverse.map Prod.swap).length ≤ 2 * P.length := by
      have h1 := up_len P v
      have h2 := hdl (v + 1)
      rw [List.length_append]
      omega
    obtain ⟨e', h⟩ := goto_go (s := s) (S := Small n D) (fun ph h => ⟨T, h⟩) hw (by omega) e
    refine ⟨P, E, v + 1, 0, q, e', _, I', hq, ?_, ?_, .stay ?_
      ⟨T, small_goto hw (by omega)⟩ h⟩
    · have : n - v = (n - (v + 1)) + 1 := by omega
      rw [this, Nat.add_mul]
      omega
    · rw [Nat.add_mul v 1]
      omega
    · simp [mach, vw, hp, hv', upPorts, downPorts]

/-- **At the end the map is an exact copy** (Prop. 9, proof, p. 130). -/
theorem finished (I : Inv G s d0 P E v p) (hp : ¬ p < G.deg (nd G s P v)) (hv : ¬ v < P.length)
    (q : ℕ) :
    ∃ f : Fin n → ℕ, Function.Injective f ∧ Represents G f s (mapOf ⟨d0, P, E, v, p, q⟩) := by
  have hvK : v = P.length := le_antisymm I.hv (by omega)
  have hall : ∀ i ≤ P.length, ∀ a < G.deg (nd G s P i), (i, a) ∈ darts E := by
    intro i hi a ha
    refine I.done i hi a ha ?_
    rcases Nat.lt_or_ge i v with h1 | h1
    · exact .inl h1
    · have : i = v := by omega
      subst this
      exact .inr ⟨rfl, by omega⟩
  have hsurj : ∀ y, ∃ i, i ≤ P.length ∧ nd G s P i = y := by
    intro y
    have h := G.connected s y
    induction h with
    | refl => exact ⟨0, Nat.zero_le _, nd_zero P⟩
    | tail _ hab ih =>
      obtain ⟨i, hi, rfl⟩ := ih
      obtain ⟨a, b, h⟩ := hab
      obtain ⟨-, j, b', hj, h1, -⟩ := darts_spec I.snd (hall i hi a (port_lt h).1)
      rw [h] at h1
      simp only [Option.some.injEq, Prod.mk.injEq] at h1
      exact ⟨j, hj, h1.1.symm⟩
  choose f hf1 hf2 using hsurj
  have hfn : ∀ i ≤ P.length, f (nd G s P i) = i := fun i hi => I.inj _ (hf1 _) _ hi (hf2 _)
  refine ⟨f, fun a b h => by rw [← hf2 a, h, hf2], ?_, ?_, ?_, ?_⟩
  · ext i
    simp only [mapOf, Finset.mem_range, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨_, hfn i (by omega)⟩, by rintro ⟨y, rfl⟩; have := hf1 y; omega⟩
  · intro y
    simp only [mapOf]
    rw [I.deg _ (hf1 y), hf2]
  · intro y a
    simp only [mapOf]
    have hl := look_spec I.snd (i := f y) (a := a)
    rw [hf2] at hl
    cases h : look E (f y) a with
    | none =>
      have : ¬ a < G.deg y := fun ha => hl.2 h (hall _ (hf1 y) a (by rw [hf2]; exact ha))
      cases h' : G.port y a with
      | none => rfl
      | some e => exact absurd (port_lt (u := e.1) (q := e.2) h').1 this
    | some e =>
      obtain ⟨-, h2, h3⟩ := hl.1 e.1 e.2 h
      rw [h3, Option.map_some]
      simp only [hfn _ h2]
  · show 0 = f s
    rw [← nd_zero (G := G) (s := s) P, hfn 0 (Nat.zero_le _)]

/-- **The loop ends** with an exact copy, within the charged number of moves. -/
theorem loop {D : ℕ} (hD : ∀ x, G.deg x ≤ D) : ∀ (μ : ℕ) {q v p : ℕ} {P E : List Quad},
    q ≤ n → Inv G s d0 P E v p → (n - v) * (n + 1) + (n - p) ≤ μ → ∀ e : Option ℕ,
    ∃ y e' σ k m, Go G s (Small n D) (nd G s P v) e (⟨d0, P, E, v, p, q⟩, .goto []) y e' σ k ∧
      mach σ (vw G s y e') = (σ, .stop m) ∧
      (∃ f : Fin n → ℕ, Function.Injective f ∧ Represents G f s m) ∧
      k + (E.length * cost n + v * (2 * (n - 1))) ≤
        (∑ x, G.deg x) / 2 * cost n + (n - 1) * (2 * (n - 1)) := by
  intro μ
  induction μ with
  | zero =>
    intro q v p P E _ I h
    have h1 := I.lt
    have h2 := I.hv
    have h3 := I.hp
    have h4 := deg_lt G (nd G s P v)
    omega
  | succ μ ih =>
    intro q v p P E hq I hμ e
    by_cases hgo : p < G.deg (nd G s P v) ∨ v < P.length
    · obtain ⟨P', E', v', p', q', e', k, I', hq', h1, h2, h3⟩ := iter hD hq I hgo e
      obtain ⟨y, e2, σ, k', m, g1, g2, g3, g4⟩ := ih hq' I' (by omega) e'
      exact ⟨y, e2, σ, _, m, h3.trans g1, g2, g3, by omega⟩
    · obtain ⟨hp, hv⟩ := not_or.1 hgo
      refine ⟨_, e, _, 0, _, .refl _ _ _, ?_, finished I hp hv q, ?_⟩
      · simp [mach, vw, hp, hv]
      · have h1 := I.lt
        have h2 := I.hv
        have h3 : E.length ≤ (∑ x, G.deg x) / 2 := by have := I.count; omega
        have h4 := Nat.mul_le_mul_right (cost n) h3
        have h5 : v * (2 * (n - 1)) ≤ (n - 1) * (2 * (n - 1)) :=
          Nat.mul_le_mul_right _ (by omega)
        omega

/-! ## Proposition 9 -/

/-- The memory bound, `O(n Δ log n)`. -/
def memBound (n D : ℕ) : ℕ :=
  (8 * n + 4 * (n * D) + 6) * (2 * Nat.log2 n + 3) + 4 * n + n * D + 11

/-- The run of the agent on every graph: it stops with an exact copy, within the bounds. -/
theorem bfs_run (G : MapGraph n) (s : Fin n) {D : ℕ} (hD : ∀ x, G.deg x ≤ D) :
    ∃ t m, (run true G s bfs t).out = some m ∧
      (∃ f : Fin n → ℕ, Function.Injective f ∧ Represents G f s m) ∧
      (run true G s bfs t).moves ≤
        (∑ x, G.deg x) / 2 * (2 * (n - 1) ^ 2 + 2) + 2 * (n - 1) ^ 2 ∧
      (run true G s bfs t).peak ≤ memBound n D := by
  have hB : ∀ σ, Small n D σ → (encS σ).length ≤ memBound n D := fun σ h => encS_len h
  have hpos : 0 < n := s.pos
  have hd := deg_lt G s
  have I : Inv G s (G.deg s) [] [] 0 0 := by
    refine ⟨hd.le, fun i _ => rfl, ?_, fun i _ => rfl, by simp, by simp [Snd], by simp [darts],
      le_refl _, Nat.zero_le _, ?_⟩
    · intro i hi j hj _
      simp only [List.length_nil] at hi hj
      omega
    · intro i hi a ha h
      omega
  obtain ⟨y, e', σ, k, m, h1, h2, h3, h4⟩ := loop hD _ (q := 0) (Nat.zero_le _) I le_rfl none
  have h0 : Small n D init :=
    ⟨⟨⟨by simp [init], by simp [init], by simp [init], by simp [init]⟩, by simp [init],
      by simp [init], by simp [init], by simp [init]⟩, by simp [init, Ph.toT],
      by simp [init, Ph.toT], by simp [init, Ph.toT], by simp [init, Ph.toT],
      by simp [init, Ph.toT], by simp [init, Ph.toT], by simp [init, Ph.toT]⟩
  have h5 : Go G s (Small n D) s none init y e' σ k :=
    .stay rfl ⟨I.tsmall hD (Nat.zero_le _), small_nil⟩ h1
  obtain ⟨t, pk, h6, h7⟩ := h5.sim hB (t := 0) (mv := 0) (pk := (encS init).length) rfl (hB _ h0)
  have h8 := run_succ h6
  rw [h2] at h8
  refine ⟨t + 1, m, by rw [h8]; rfl, h3, ?_, by rw [h8]; exact h7⟩
  rw [h8]
  show 0 + k ≤ _
  have e1 : (n - 1) * (2 * (n - 1)) = 2 * (n - 1) ^ 2 := by ring
  rw [e1] at h4
  unfold cost at h4
  omega

/-- The configuration at the stop is the configuration of any stopped time. -/
theorem lastConf_eq {alg : Algo} {w : Inst} {t : ℕ} {m : LabelledMap}
    (h : (runOn true alg w t).out = some m) : lastConf true alg w = runOn true alg w t := by
  classical
  have hs : Stops true alg w := ⟨t, by rw [h]; rfl⟩
  unfold lastConf
  rw [dite_eq_left hs]
  obtain ⟨m', hm'⟩ := Option.isSome_iff_exists.1 (Nat.find_spec hs)
  have hle : Nat.find hs ≤ t := Nat.find_min' hs (by rw [h]; rfl)
  have := step_out hm' (t - Nat.find hs)
  rw [Nat.add_sub_cancel' hle] at this
  exact this.symm

theorem deg_le_degree (w : Inst) (x : Fin w.n) :
    w.G.deg x ≤ model_single_marked.degree w := Finset.le_sup (f := w.G.deg) (Finset.mem_univ x)

/-- **Prop. 9, correctness**: the algorithm outputs an exact copy of every graph, from every
start. -/
theorem solver_solves (w : Inst) : model_single_marked.Solves solver w := by
  obtain ⟨t, m, h1, h2, -, -⟩ := bfs_run w.G w.start (deg_le_degree w)
  exact ⟨t, m, h1, h2⟩

theorem solver_stops (w : Inst) : model_single_marked.timeBounded solver w := by
  obtain ⟨t, m, h1, -⟩ := bfs_run w.G w.start (deg_le_degree w)
  exact ⟨t, by show (run true w.G w.start bfs t).out.isSome = true; rw [h1]; rfl⟩

/-- **Prop. 9, explicit number of moves**: `m (2 (n - 1)² + 2) + 2 (n - 1)²`. -/
theorem solver_time (w : Inst) : model_single_marked.time solver w ≤
    model_single_marked.edges w * (2 * (model_single_marked.size w - 1) ^ 2 + 2) +
      2 * (model_single_marked.size w - 1) ^ 2 := by
  obtain ⟨t, m, h1, -, h3, -⟩ := bfs_run w.G w.start (deg_le_degree w)
  show (lastConf true solver w).moves ≤ _
  rw [lastConf_eq (alg := solver) (w := w) (t := t) (m := m) h1]
  exact h3

/-- **Prop. 9, explicit memory**: `memBound n Δ` bits. -/
theorem solver_bits (w : Inst) : model_single_marked.bits solver w ≤
    memBound (model_single_marked.size w) (model_single_marked.degree w) := by
  obtain ⟨t, m, h1, -, -, h4⟩ := bfs_run w.G w.start (deg_le_degree w)
  show (lastConf true solver w).peak ≤ _
  rw [lastConf_eq (alg := solver) (w := w) (t := t) (m := m) h1]
  exact h4

/-- With two nodes or more some node has a port. -/
theorem degree_pos (w : Inst) (h : 2 ≤ w.n) : 1 ≤ model_single_marked.degree w := by
  by_contra h0
  have hz : ∀ x, w.G.deg x = 0 := fun x => by have := deg_le_degree w x; omega
  have hall : ∀ y, y = w.start := by
    intro y
    have hc := w.G.connected w.start y
    induction hc with
    | refl => rfl
    | tail _ hab _ =>
      obtain ⟨a, b, hab⟩ := hab
      have := (port_lt hab).1
      rw [hz] at this
      omega
  have h1 := hall ⟨0, by omega⟩
  have h2 := hall ⟨1, by omega⟩
  have := congrArg Fin.val (h1.trans h2.symm)
  simp at this

/-- **`O(n³ Δ)` moves**, with the constant 4. -/
theorem solver_time_bigO (w : Inst) : model_single_marked.time solver w ≤
    4 * (model_single_marked.size w ^ 3 * model_single_marked.degree w) := by
  have h := solver_time w
  have hsum : ∑ x, w.G.deg x ≤ w.n * model_single_marked.degree w := by
    simpa using Finset.sum_le_card_nsmul Finset.univ w.G.deg _ fun x _ => deg_le_degree w x
  have hm : model_single_marked.edges w ≤ w.n * model_single_marked.degree w :=
    (Nat.div_le_self _ _).trans hsum
  have hs : model_single_marked.size w = w.n := rfl
  rw [hs] at h ⊢
  rcases Nat.lt_or_ge w.n 2 with h2 | h2
  · have h3 : w.n = 1 := by have := w.start.pos; omega
    have h4 : model_single_marked.edges w = 0 := by
      have : ∑ x, w.G.deg x = 0 := Finset.sum_eq_zero fun x _ => by
        have := deg_lt w.G x
        omega
      show (∑ x, w.G.deg x) / 2 = 0
      rw [this]
    rw [h4, h3] at h
    simp at h
    omega
  · have hd := degree_pos w h2
    generalize model_single_marked.degree w = D at *
    generalize model_single_marked.edges w = m at *
    generalize model_single_marked.time solver w = T at *
    obtain ⟨k, hk⟩ : ∃ k, w.n = k + 2 := ⟨w.n - 2, by omega⟩
    rw [hk] at h hm ⊢
    have e1 : k + 2 - 1 = k + 1 := by omega
    rw [e1] at h
    have h5 := Nat.mul_le_mul_right (2 * (k + 1) ^ 2 + 2) hm
    have h6 : 2 * (k + 1) ^ 2 ≤ (2 * (k + 1) ^ 2) * D := Nat.le_mul_of_pos_right _ hd
    have h7 : (k + 2) * D * (2 * (k + 1) ^ 2 + 2) + (2 * (k + 1) ^ 2) * D ≤
        4 * ((k + 2) ^ 3 * D) := by
      have : (k + 2) * (2 * (k + 1) ^ 2 + 2) + 2 * (k + 1) ^ 2 ≤ 4 * (k + 2) ^ 3 := by
        ring_nf; nlinarith [Nat.zero_le k]
      calc _ = ((k + 2) * (2 * (k + 1) ^ 2 + 2) + 2 * (k + 1) ^ 2) * D := by ring
        _ ≤ 4 * (k + 2) ^ 3 * D := Nat.mul_le_mul_right D this
        _ = _ := by ring
    omega

/-- **`O(n Δ log n)` bits**, with the constant 110. -/
theorem solver_bits_bigO (w : Inst) : model_single_marked.bits solver w ≤
    110 * (model_single_marked.size w * model_single_marked.degree w *
      Nat.log2 (model_single_marked.size w)) + 110 := by
  have h := solver_bits w
  have hs : model_single_marked.size w = w.n := rfl
  rw [hs] at h ⊢
  unfold memBound at h
  rcases Nat.lt_or_ge w.n 2 with h2 | h2
  · have h3 : w.n = 1 := by have := w.start.pos; omega
    have h4 : model_single_marked.degree w = 0 := by
      refine Nat.le_zero.1 ?_
      show Finset.univ.sup w.G.deg ≤ 0
      refine Finset.sup_le fun x _ => ?_
      have := deg_lt w.G x
      omega
    rw [h4, h3] at h
    have h5 : Nat.log2 1 = 0 := by decide
    rw [h5] at h
    omega
  · have hd := degree_pos w h2
    have hl : 1 ≤ Nat.log2 w.n := by
      rw [Nat.log2_def, ite_eq_left h2]; omega
    generalize model_single_marked.degree w = D at *
    generalize model_single_marked.bits solver w = T at *
    generalize Nat.log2 w.n = l at *
    generalize w.n = n at *
    have a1 : n * D ≤ n * D * l := Nat.le_mul_of_pos_right _ hl
    have a2 : n * l ≤ n * D * l := Nat.mul_le_mul_right l (Nat.le_mul_of_pos_right n hd)
    have a3 : n ≤ n * l := Nat.le_mul_of_pos_right _ hl
    have a4 : l ≤ n * l := Nat.le_mul_of_pos_left _ (by omega)
    have e : (8 * n + 4 * (n * D) + 6) * (2 * l + 3) + 4 * n + n * D + 11 =
        16 * (n * l) + 8 * (n * D * l) + 12 * l + 28 * n + 13 * (n * D) + 29 := by ring
    rw [e] at h
    omega

/-- **Prop. 9 as the paper states it**: one agent, told nothing about the graph (it is the same for
every known bound `N`), maps every graph from every marked start in `O(n³ Δ)` moves with
`O(n Δ log n)` bits. -/
theorem prop9_no_knowledge : ∃ A : Agent, ∀ alg : Algo, (∀ N, alg N = A) → ∀ w : Inst,
    model_single_marked.Solves alg w ∧
    model_single_marked.time alg w ≤
      4 * (model_single_marked.size w ^ 3 * model_single_marked.degree w) ∧
    model_single_marked.bits alg w ≤
      110 * (model_single_marked.size w * model_single_marked.degree w *
        Nat.log2 (model_single_marked.size w)) + 110 := by
  refine ⟨bfs, fun alg h w => ?_⟩
  have : alg = solver := funext h
  subst this
  exact ⟨solver_solves w, solver_time_bigO w, solver_bits_bigO w⟩

/-- **Row `_2`, [Chalopin2010Map] Prop. 9**: a marked start, `O(n³ Δ)` moves and `O(n Δ log n)`
bits. -/
theorem Chalopin2010Map_single_2_at_model :
    Claims.map_construction.obligation_Chalopin2010Map_single_2 model_single_marked
      model_single_marked_assumptions :=
  ⟨solver, 0, ⟨k2, trivial, trivial⟩, trivial, ⟨110, fun w _ => solver_bits_bigO w⟩,
    ⟨⟨4, fun w _ => (solver_time_bigO w).trans (Nat.le_add_right _ _)⟩,
      fun w _ => solver_stops w⟩,
    fun w _ => solver_solves w⟩

end MobilityMatters.Survey.MapConstruction.SingleProof
