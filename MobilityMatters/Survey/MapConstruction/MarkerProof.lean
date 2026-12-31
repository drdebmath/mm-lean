module

public import MobilityMatters.Survey.MapConstruction.Marker
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Map construction with one marker: the algorithm of [Dudek1991Robotic] and its bound

The model is `Marker.lean`.  Papers: [Dudek1991Robotic], pp. 860-865, at `k = 1` marker.

| Source | Lean | Status |
|---|---|---|
| generated row `obligation_Dudek1991Robotic_marker_0` (time `O(m n)`) | `Dudek1991Robotic_marker_0_at_model` | PROVED |
| p. 863, V: one marker is sufficient to build a graph isomorphic to the world | `dudek_solves` | PROVED |
| eq. (4), p. 861, at `k = 1`: at most `7mn - 3n²` plus lower-order moves | `dudek_time` (`time + 3n² ≤ 7mn + 3n`), `dudek_time_le` (`time ≤ 7mn`) | PROVED for edge traversals |
| p. 861: mechanical steps, marker operations included | `dudek_mechanical_steps_le` (at most `14mn`) | PROVED; the constant of eq. (4) for mechanical steps is NOT STATED |
| eq. (4) for `k ≥ 2` markers; the variant that marks both ends of an edge; the computation time | none | NOT STATED |

**The algorithm** (`iter`, one edge at a time).  Go to an unexplored exit `i` of an explored node
`v`, cross it, put the marker down, return, and search the explored part.  Marker not met: cross
again, fetch it, and add a new node.  Marker met at `z`: carry it to `v`, return to `z`, and try the
unexplored exits of `z` until the marker shows; the graph is simple, so that exit is the edge.  Stop
when no exit is unexplored.  One algorithm, told neither `n` nor `m`, for every world and start.

**The count.**  A walk in the explored part costs at most `n_S - 1` moves and a search at most
`2 (n_S - 1)`, as in Table I (p. 862).  An edge to a known node costs at most `7 (n - 1) + 2` moves
and an edge to a new node at most `3 n` (`iter_spec`).  The walks and tours are selected by
`Classical.choice` among those of the stated length; they are finite objects of the robot's own map.

**Remarks on the source** (a scan: pp. 861 and 864 checked on the page image, the rest read by OCR).
* The paper has no correctness proof: p. 861 refers to a technical report of 1988 for it.  The
  proof here is our own.
* The appendix (p. 864) describes `search()` as a breadth-first traversal.  Visiting the nodes
  literally in breadth-first order does not meet the charge `2 (n_S - 1)` of Table I: on spiders
  with three long legs the walk between consecutive nodes grows with the legs (observed in a
  simulation, not proved here).  The search here is a closed walk that meets Table I.
* `walk` announces a pick-up at each step on the way to `v`; it has no effect when the marker is
  already carried, but `ops` counts it.
-/

namespace MobilityMatters.Survey.MapConstruction.MarkerProof

open MobilityMatters.Formalization

/-! ## Programs: a finite strategy of moves, each followed by a look -/

/-- A finite program: return a value, or make one move and continue with the view after it. -/
inductive Prog (α : Type) : Type
  | ret (a : α)
  | move (op : MarkerOp) (r : ℕ) (k : MarkView → Prog α)

/-- Run a program, then the program its value selects. -/
def Prog.bind {α β : Type} : Prog α → (α → Prog β) → Prog β
  | .ret a, f => f a
  | .move op r k, f => .move op r fun v => (k v).bind f

/-- The physical situation: the robot's node, the hidden port of the entry edge, the marker. -/
structure Phys (n : ℕ) where
  /-- the robot's node -/
  node : Fin n
  /-- the port of the entry edge -/
  ref : ℕ
  /-- the node of the marker, `none` when carried -/
  marker : Option (Fin n)

variable {n : ℕ} {G : MapGraph n}

/-- What the robot senses. -/
def view (G : MapGraph n) (c : Phys n) : MarkView :=
  ⟨G.deg c.node, decide (c.marker = some c.node)⟩

/-- One move, as in `markStep`. -/
def go (G : MapGraph n) (op : MarkerOp) (r : ℕ) (c : Phys n) : Phys n :=
  ⟨((G.port c.node ((c.ref + r) % G.deg c.node)).getD (c.node, c.ref)).1,
   ((G.port c.node ((c.ref + r) % G.deg c.node)).getD (c.node, c.ref)).2,
   markOp c.node c.marker op⟩

/-- `Exec G p c t a c'`: from `c` the program `p` returns `a` in `c'` after `t` moves. -/
inductive Exec (G : MapGraph n) {α : Type} : Prog α → Phys n → ℕ → α → Phys n → Prop
  | ret (a : α) (c : Phys n) : Exec G (.ret a) c 0 a c
  | move (op : MarkerOp) (r : ℕ) (k : MarkView → Prog α) (c : Phys n) (t : ℕ) (a : α)
      (c' : Phys n) (h : Exec G (k (view G (go G op r c))) (go G op r c) t a c') :
      Exec G (.move op r k) c (t + 1) a c'

theorem Exec.step {α : Type} {op : MarkerOp} {r : ℕ} {k : MarkView → Prog α} {c c1 c' : Phys n}
    {t : ℕ} {a : α} (h : go G op r c = c1) (hk : Exec G (k (view G c1)) c1 t a c') :
    Exec G (.move op r k) c (t + 1) a c' := by
  subst h; exact .move _ _ _ _ _ _ _ hk

theorem Exec.bind {α β : Type} {p : Prog α} {f : α → Prog β} {c c' c'' : Phys n} {t t' : ℕ}
    {a : α} {b : β} (h : Exec G p c t a c') (h' : Exec G (f a) c' t' b c'') :
    Exec G (p.bind f) c (t + t') b c'' := by
  induction h with
  | ret a c => simpa [Prog.bind] using h'
  | move op r k c t a c' _ ih =>
    have := Exec.move (G := G) op r (fun v => (k v).bind f) c _ _ _ (ih h')
    rw [show t + 1 + t' = t + t' + 1 by omega]
    exact this

/-! ## The robot's partial map, walks and tours in it -/

/-- The explored part: the nodes `0, …, L` (`0` is the start), their degrees, and the explored
exits; `port x p = some (y, q)` when exit `p` of `x` is known to lead to exit `q` of `y`. -/
structure PMap where
  /-- the last node -/
  L : ℕ
  /-- the degrees -/
  deg : ℕ → ℕ
  /-- the explored exits -/
  port : ℕ → ℕ → Option (ℕ × ℕ)

/-- A walk along explored edges; a step `(p, y, q)` leaves by `p` and enters `y` by `q`. -/
inductive Walk (S : PMap) : ℕ → List (ℕ × ℕ × ℕ) → ℕ → Prop
  | nil (x : ℕ) : Walk S x [] x
  | cons {x p y q z : ℕ} {l : List (ℕ × ℕ × ℕ)} (h : S.port x p = some (y, q))
      (hw : Walk S y l z) : Walk S x ((p, y, q) :: l) z

/-- The walk enters `y`. -/
def Sees (l : List (ℕ × ℕ × ℕ)) (y : ℕ) : Prop := ∃ p q, (p, y, q) ∈ l

variable {S S' : PMap}

theorem Walk.append {x y z : ℕ} {l l' : List (ℕ × ℕ × ℕ)} (h : Walk S x l y)
    (h' : Walk S y l' z) : Walk S x (l ++ l') z := by
  induction h with
  | nil => exact h'
  | cons hp _ ih => exact .cons hp (ih h')

theorem Walk.split {p y q z : ℕ} {l1 l2 : List (ℕ × ℕ × ℕ)} : ∀ {x : ℕ},
    Walk S x (l1 ++ (p, y, q) :: l2) z → Walk S x (l1 ++ [(p, y, q)]) y ∧ Walk S y l2 z := by
  induction l1 with
  | nil => intro x h; cases h with | cons hp hw => exact ⟨.cons hp (.nil _), hw⟩
  | cons a l1 ih =>
    intro x h
    cases h with
    | cons hp hw => exact ⟨.cons hp (ih hw).1, (ih hw).2⟩

theorem Walk.rev (hs : ∀ x p y q, S.port x p = some (y, q) → S.port y q = some (x, p))
    {x y : ℕ} {l : List (ℕ × ℕ × ℕ)} (h : Walk S x l y) :
    ∃ l', Walk S y l' x ∧ l'.length = l.length := by
  induction h with
  | nil x => exact ⟨[], .nil _, rfl⟩
  | cons hp _ ih =>
    obtain ⟨l', h1, h2⟩ := ih
    exact ⟨_, h1.append (.cons (hs _ _ _ _ hp) (.nil _)), by simp [h2]⟩

theorem Walk.last {x z : ℕ} {l : List (ℕ × ℕ × ℕ)} (h : Walk S x l z) : z = x ∨ Sees l z := by
  induction h with
  | nil => exact .inl rfl
  | @cons x p y q z l _ _ ih =>
    right
    rcases ih with rfl | ⟨a, b, hm⟩
    · exact ⟨p, q, by simp⟩
    · exact ⟨a, b, by simp [hm]⟩

theorem Walk.mono (h : ∀ x p e, S.port x p = some e → S'.port x p = some e) {x z : ℕ}
    {l : List (ℕ × ℕ × ℕ)} (hw : Walk S x l z) : Walk S' x l z := by
  induction hw with
  | nil => exact .nil _
  | cons hp _ ih => exact .cons (h _ _ _ hp) ih

/-- A closed walk from `x` through every explored node, of at most `2 (n_S - 1)` moves: the
charge of Table I (p. 862) for `search()`. -/
def Tour (S : PMap) (x : ℕ) (l : List (ℕ × ℕ × ℕ)) : Prop :=
  Walk S x l x ∧ l.length ≤ 2 * S.L ∧ ∀ y ≤ S.L, y = x ∨ Sees l y

theorem Tour.rotate {x v : ℕ} {l : List (ℕ × ℕ × ℕ)} (h : Tour S x l) (hv : v ≤ S.L) :
    ∃ l', Tour S v l' := by
  rcases h.2.2 v hv with rfl | ⟨p, q, hm⟩
  · exact ⟨l, h⟩
  · obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hm
    obtain ⟨hw, hl, ha⟩ := h
    obtain ⟨h1, h2⟩ := hw.split
    refine ⟨l2 ++ (l1 ++ [(p, v, q)]), h2.append h1, by simp at hl ⊢; omega, fun y hy => ?_⟩
    rcases ha y hy with rfl | ⟨a, b, hm⟩
    · rcases h2.last with e | ⟨a, b, hm⟩
      · exact .inl e
      · exact .inr ⟨a, b, by simp [hm]⟩
    · refine .inr ⟨a, b, ?_⟩
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
      tauto

/-- Going round a tour the shorter way: any two explored nodes are at most `n_S - 1` apart. -/
theorem Tour.path (hs : ∀ x p y q, S.port x p = some (y, q) → S.port y q = some (x, p))
    {x y : ℕ} {l : List (ℕ × ℕ × ℕ)} (h : Tour S x l) (hy : y ≤ S.L) :
    ∃ l', Walk S x l' y ∧ l'.length ≤ S.L := by
  rcases h.2.2 y hy with rfl | ⟨p, q, hm⟩
  · exact ⟨[], .nil _, by simp⟩
  · obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hm
    obtain ⟨hw, hl, -⟩ := h
    obtain ⟨h1, h2⟩ := hw.split
    by_cases hc : (l1 ++ [(p, y, q)]).length ≤ S.L
    · exact ⟨_, h1, hc⟩
    · obtain ⟨l', h3, h4⟩ := h2.rev hs
      exact ⟨l', h3, by simp at hl hc; omega⟩

/-- Record that the exits `i` of `v` and `j` of `z` are the ends of one edge. -/
def PMap.link (S : PMap) (v i z j : ℕ) : PMap where
  L := S.L
  deg := S.deg
  port x p := if x = v ∧ p = i then some (z, j) else if x = z ∧ p = j then some (v, i)
    else S.port x p

/-- Add a new node of degree `d`. -/
def PMap.grow (S : PMap) (d : ℕ) : PMap where
  L := S.L + 1
  deg x := if x = S.L + 1 then d else S.deg x
  port := S.port

theorem link_le {v i z j : ℕ} (h1 : S.port v i = none) (h2 : S.port z j = none) (x p : ℕ)
    (e : ℕ × ℕ) (h : S.port x p = some e) : (S.link v i z j).port x p = some e := by
  have a : ¬ (x = v ∧ p = i) := by rintro ⟨rfl, rfl⟩; rw [h1] at h; cases h
  have b : ¬ (x = z ∧ p = j) := by rintro ⟨rfl, rfl⟩; rw [h2] at h; cases h
  simp only [PMap.link, a, b, ite_false, h]

/-! ## The algorithm -/

/-- The exit number to announce, entered by `e`, to leave by `p` at a node of degree `d`. -/
def exitNo (d e p : ℕ) : ℕ := p + (d - e % d)

/-- Follow a walk with the same marker operation at each step; returns the node and the exit
it was entered by. -/
def walk (S : PMap) (op : MarkerOp) : ℕ → ℕ → List (ℕ × ℕ × ℕ) → Prog (ℕ × ℕ)
  | x, e, [] => .ret (x, e)
  | x, e, (p, y, q) :: l => .move op (exitNo (S.deg x) e p) fun _ => walk S op y q l

/-- `search()`: follow a walk until the marker shows. -/
def search (S : PMap) : ℕ → ℕ → List (ℕ × ℕ × ℕ) → Prog (Bool × ℕ × ℕ)
  | x, e, [] => .ret (false, x, e)
  | x, e, (p, y, q) :: l => .move .null (exitNo (S.deg x) e p) fun v =>
      if v.marker then .ret (true, y, q) else search S y q l

/-- Try the exits of `z` in turn, returning after each miss, until the marker shows. -/
def probe (S : PMap) (z : ℕ) : List ℕ → ℕ → Prog ℕ
  | [], _ => .ret 0
  | p :: ps, e => .move .null (exitNo (S.deg z) e p) fun v =>
      if v.marker then .ret p else .move .null 0 fun _ => probe S z ps p

/-- The robot's memory between two edges: the map, the node and the exit it was entered by. -/
structure St where
  /-- the partial map -/
  S : PMap
  /-- the robot's node in it -/
  x : ℕ
  /-- the exit the node was entered by -/
  e : ℕ

/-- An unexplored exit. -/
def Open (S : PMap) (t : ℕ × ℕ) : Prop := t.1 ≤ S.L ∧ t.2 < S.deg t.1 ∧ S.port t.1 t.2 = none

open Classical in
/-- An unexplored exit, if there is one. -/
noncomputable def target (S : PMap) : ℕ × ℕ := if h : ∃ t, Open S t then h.choose else (0, 0)

open Classical in
/-- A walk of at most `n_S - 1` moves from `x` to `y`. -/
noncomputable def path (S : PMap) (x y : ℕ) : List (ℕ × ℕ × ℕ) :=
  if h : ∃ l, Walk S x l y ∧ l.length ≤ S.L then h.choose else []

open Classical in
/-- A tour from `x`. -/
noncomputable def tour (S : PMap) (x : ℕ) : List (ℕ × ℕ × ℕ) :=
  if h : ∃ l, Tour S x l then h.choose else []

/-- The unexplored exits of `z`. -/
def free (S : PMap) (z : ℕ) : List ℕ := (List.range (S.deg z)).filter fun p => (S.port z p).isNone

/-- After the search for the far end of the edge `(v, i)`.  Marker not met: fetch it, the far end
is a new node.  Met at `z`: take it to `v`, go back to `z`, and find the edge by the marker. -/
noncomputable def afterSearch (S : PMap) (v i : ℕ) : Bool × ℕ × ℕ → Prog St
  | (false, _, e) => .move .null (exitNo (S.deg v) e i) fun w =>
      .ret ⟨(S.grow w.deg).link v i (S.L + 1) 0, S.L + 1, 0⟩
  | (true, z, e) => (walk S .pick z e (path S z v)).bind fun a =>
      (walk S .drop v a.2 (path S v z)).bind fun b =>
      (probe S z (free S z) b.2).bind fun j => .ret ⟨S.link v i z j, v, i⟩

/-- Explore one edge: go to an unexplored exit `(v, i)`, cross it, drop the marker at its far
end, return, and search the explored part for the marker. -/
noncomputable def iter (s : St) : Prog St :=
  (walk s.S .pick s.x s.e (path s.S s.x (target s.S).1)).bind fun a =>
    .move .pick (exitNo (s.S.deg (target s.S).1) a.2 (target s.S).2) fun _ =>
    .move .drop 0 fun _ =>
    (search s.S (target s.S).1 (target s.S).2 (tour s.S (target s.S).1)).bind
      (afterSearch s.S (target s.S).1 (target s.S).2)

open Classical in
/-- Start the next edge when the last one is finished and an exit is unexplored. -/
noncomputable def norm : Prog St → Prog St
  | .ret s => if ∃ t, Open s.S t then iter s else .ret s
  | .move op r k => .move op r k

/-- The program left after the views `h` (latest first) and the present view. -/
noncomputable def waiting : List MarkView → MarkView → Prog St
  | [], v => .ret ⟨⟨0, fun _ => v.deg, fun _ _ => none⟩, 0, 0⟩
  | w :: h, v => match norm (waiting h w) with
    | .move _ _ k => k v
    | .ret s => .ret s

/-- The output: the explored map, with the start marked. -/
def PMap.toMap (S : PMap) : LabelledMap := ⟨Finset.range (S.L + 1), S.deg, S.port, 0⟩

/-- **The algorithm of [Dudek1991Robotic]** with one marker. -/
noncomputable def dudek : MarkAlgo
  | [] => .stop mapK1
  | v :: h => match norm (waiting h v) with
    | .move op r _ => .move op r
    | .ret s => .stop s.S.toMap

/-! ## Arithmetic of the local orders -/

theorem exit_arith {d r e s p : ℕ} (hd : 0 < d) (h : r % d = (e + s) % d) :
    (r + exitNo d e p) % d = (p + s) % d := by
  have h1 := Nat.mod_lt e hd
  have h2 := Nat.div_add_mod e d
  unfold exitNo
  rw [← Nat.mod_add_mod, h, Nat.mod_add_mod]
  have : e + s + (p + (d - e % d)) = (p + s) + d * (e / d + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    generalize d * (e / d) = a at *
    omega
  rw [this, Nat.add_mul_mod_self_left]

/-- The number of the port `q` in the order rotated by `r`. -/
def unrot (d q r : ℕ) : ℕ := (q + (d - r % d)) % d

theorem unrot_rot {d q r : ℕ} (hq : q < d) : (unrot d q r + r) % d = q := by
  have h1 := Nat.mod_lt r (by omega : 0 < d)
  have h2 := Nat.div_add_mod r d
  unfold unrot
  rw [Nat.mod_add_mod]
  have : q + (d - r % d) + r = q + d * (r / d + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    generalize d * (r / d) = a at *
    omega
  rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq]

theorem unrot_lt {d q r : ℕ} (hq : q < d) : unrot d q r < d := Nat.mod_lt _ (by omega)

theorem rot_inj {d a b r : ℕ} (ha : a < d) (hb : b < d) (h : (a + r) % d = (b + r) % d) :
    a = b := by
  have : a % d = b % d := Nat.ModEq.add_right_cancel' r h
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

theorem rot_unrot {d q r : ℕ} (hq : q < d) : unrot d ((q + r) % d) r = q :=
  rot_inj (unrot_lt (Nat.mod_lt _ (by omega))) hq (unrot_rot (Nat.mod_lt _ (by omega)))

theorem port_lt {v u : Fin n} {p q : ℕ} (h : G.port v p = some (u, q)) :
    p < G.deg v ∧ q < G.deg u :=
  ⟨(G.exists_port _ _).1 (by rw [h]; rfl),
    (G.exists_port _ _).1 (by rw [G.inv _ _ _ _ h]; rfl)⟩

theorem port_ex {v : Fin n} {p : ℕ} (h : p < G.deg v) : ∃ u q, G.port v p = some (u, q) := by
  obtain ⟨⟨u, q⟩, h⟩ := Option.isSome_iff_exists.1 ((G.exists_port v p).2 h)
  exact ⟨u, q, h⟩

theorem go_exit {op : MarkerOp} {c : Phys n} {v u : Fin n} {e s p q : ℕ} (hv : c.node = v)
    (hr : c.ref % G.deg v = (e + s) % G.deg v)
    (h : G.port v ((p + s) % G.deg v) = some (u, q)) :
    go G op (exitNo (G.deg v) e p) c = ⟨u, q, markOp v c.marker op⟩ := by
  subst hv
  have hd : 0 < G.deg c.node := by have := (port_lt h).1; omega
  simp only [go, exit_arith hd hr, h, Option.getD_some]

theorem go_back {op : MarkerOp} {u v : Fin n} {p q : ℕ} {mk : Option (Fin n)}
    (h : G.port v p = some (u, q)) : go G op 0 ⟨u, q, mk⟩ = ⟨v, p, markOp u mk op⟩ := by
  simp only [go, Nat.add_zero, Nat.mod_eq_of_lt (port_lt h).2, G.inv _ _ _ _ h, Option.getD_some]

theorem deg_le (G : MapGraph n) (v : Fin n) : G.deg v ≤ n - 1 := by
  classical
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
  simpa [Finset.card_erase_of_mem] using h

/-! ## The partial map embeds in the graph -/

/-- The explored part is a part of `G`: `g` names the nodes, `ρ` rotates the local orders. -/
structure Emb (G : MapGraph n) (S : PMap) (g : ℕ → Fin n) (ρ : ℕ → ℕ) : Prop where
  /-- distinct names are distinct nodes -/
  inj : ∀ x ≤ S.L, ∀ y ≤ S.L, g x = g y → x = y
  /-- the degrees are right -/
  deg : ∀ x ≤ S.L, S.deg x = G.deg (g x)
  /-- the explored exits are right, up to the rotations -/
  port : ∀ x p y q, S.port x p = some (y, q) → x ≤ S.L ∧ p < S.deg x ∧ y ≤ S.L ∧ q < S.deg y ∧
    G.port (g x) ((p + ρ x) % G.deg (g x)) = some (g y, (q + ρ y) % G.deg (g y))
  /-- an explored edge is known at both ends -/
  symm : ∀ x p y q, S.port x p = some (y, q) → S.port y q = some (x, p)

/-- The robot stands at the node `x` of its map, entered by the exit `e`. -/
structure Loc (G : MapGraph n) (S : PMap) (g : ℕ → Fin n) (ρ : ℕ → ℕ) (c : Phys n)
    (x e : ℕ) : Prop where
  /-- `x` is a node of the map -/
  le : x ≤ S.L
  /-- the robot is there -/
  node : c.node = g x
  /-- `e` is the exit it was entered by -/
  ref : c.ref % G.deg (g x) = (e + ρ x) % G.deg (g x)

variable {g : ℕ → Fin n} {ρ : ℕ → ℕ}

theorem Emb.L_lt (E : Emb G S g ρ) : S.L + 1 ≤ n := by
  have := Fintype.card_le_of_injective (fun x : Fin (S.L + 1) => g x.val) fun a b h =>
    Fin.ext (E.inj _ (by omega) _ (by omega) h)
  simpa using this

theorem Emb.link (E : Emb G S g ρ) {v i z j : ℕ} (hv : v ≤ S.L) (hi : i < S.deg v)
    (hz : z ≤ S.L) (hj : j < S.deg z) (hvz : v ≠ z)
    (hG : G.port (g v) ((i + ρ v) % G.deg (g v)) = some (g z, (j + ρ z) % G.deg (g z)))
    (h1 : S.port v i = none) (h2 : S.port z j = none) : Emb G (S.link v i z j) g ρ where
  inj := E.inj
  deg := E.deg
  port x p y q h := by
    simp only [PMap.link] at h ⊢
    split_ifs at h with a b
    · obtain ⟨rfl, rfl⟩ := a; cases h; exact ⟨hv, hi, hz, hj, hG⟩
    · obtain ⟨rfl, rfl⟩ := b; cases h; exact ⟨hz, hj, hv, hi, G.inv _ _ _ _ hG⟩
    · exact E.port _ _ _ _ h
  symm x p y q h := by
    simp only [PMap.link] at h ⊢
    split_ifs at h with a b
    · obtain ⟨rfl, rfl⟩ := a; cases h; simp [hvz.symm]
    · obtain ⟨rfl, rfl⟩ := b; cases h; simp
    · exact link_le h1 h2 _ _ _ (E.symm _ _ _ _ h)

theorem Emb.grow (E : Emb G S g ρ) {u : Fin n} (q0 : ℕ) (hu : ∀ x ≤ S.L, g x ≠ u) :
    Emb G (S.grow (G.deg u)) (Function.update g (S.L + 1) u)
      (Function.update ρ (S.L + 1) q0) where
  inj x hx y hy h := by
    simp only [PMap.grow] at hx hy
    by_cases a : x = S.L + 1 <;> by_cases b : y = S.L + 1
    · omega
    · subst a; rw [Function.update_self, Function.update_of_ne b] at h
      exact absurd h.symm (hu y (by omega))
    · subst b; rw [Function.update_self, Function.update_of_ne a] at h
      exact absurd h (hu x (by omega))
    · rw [Function.update_of_ne a, Function.update_of_ne b] at h
      exact E.inj _ (by omega) _ (by omega) h
  deg x hx := by
    simp only [PMap.grow] at hx ⊢
    by_cases a : x = S.L + 1
    · subst a; simp
    · rw [ite_eq_right a, Function.update_of_ne a]; exact E.deg _ (by omega)
  port x p y q h := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := E.port _ _ _ _ h
    have a : x ≠ S.L + 1 := by omega
    have b : y ≠ S.L + 1 := by omega
    simp only [PMap.grow, ite_eq_right a, ite_eq_right b, Function.update_of_ne a, Function.update_of_ne b]
    exact ⟨by omega, h2, by omega, h4, h5⟩
  symm := E.symm

/-! ## The programs do what they say -/

theorem walk_spec (E : Emb G S g ρ) (op : MarkerOp) (Q : Option (Fin n) → Fin n → Prop)
    (hQ : ∀ a b mk, Q mk a → Q (markOp a mk op) b) {x y : ℕ} {l : List (ℕ × ℕ × ℕ)}
    (h : Walk S x l y) : ∀ (e : ℕ) (c : Phys n), Loc G S g ρ c x e → Q c.marker c.node →
    ∃ e' c', Exec G (walk S op x e l) c l.length (y, e') c' ∧ Loc G S g ρ c' y e' ∧
      Q c'.marker c'.node := by
  induction h with
  | nil x => intro e c hl hq; exact ⟨e, c, .ret _ _, hl, hq⟩
  | @cons x p y q z l hp _ ih =>
    intro e c hl hq
    obtain ⟨hx, hpd, hy, hqd, hG⟩ := E.port _ _ _ _ hp
    have hg := go_exit (op := op) hl.node hl.ref hG
    rw [← E.deg _ hx] at hg
    obtain ⟨e', c', h1, h2, h3⟩ := ih q ⟨g y, (q + ρ y) % G.deg (g y), markOp (g x) c.marker op⟩
      ⟨hy, rfl, Nat.mod_mod _ _⟩ (hQ _ _ _ (hl.node ▸ hq))
    exact ⟨e', c', Exec.step hg h1, h2, h3⟩

theorem search_spec (E : Emb G S g ρ) {u : Fin n} {x y : ℕ} {l : List (ℕ × ℕ × ℕ)}
    (h : Walk S x l y) : ∀ (e : ℕ) (c : Phys n), Loc G S g ρ c x e → c.marker = some u →
    ∃ b z e' c' t, Exec G (search S x e l) c t (b, z, e') c' ∧ t ≤ l.length ∧
      c'.marker = some u ∧ Loc G S g ρ c' z e' ∧
      ((b = false ∧ z = y ∧ ∀ w, Sees l w → g w ≠ u) ∨ (b = true ∧ g z = u)) := by
  induction h with
  | nil x =>
    intro e c hl hm
    exact ⟨false, x, e, c, 0, .ret _ _, le_rfl, hm, hl, .inl ⟨rfl, rfl, by simp [Sees]⟩⟩
  | @cons x p y q z l hp _ ih =>
    intro e c hl hm
    obtain ⟨hx, hpd, hy, hqd, hG⟩ := E.port _ _ _ _ hp
    have hg := go_exit (op := .null) hl.node hl.ref hG
    rw [← E.deg _ hx] at hg
    simp only [markOp, hm] at hg
    have hl' : Loc G S g ρ ⟨g y, (q + ρ y) % G.deg (g y), some u⟩ y q :=
      ⟨hy, rfl, Nat.mod_mod _ _⟩
    by_cases hu : g y = u
    · refine ⟨true, y, q, _, 1, Exec.step hg ?_, by simp, rfl, hl', .inr ⟨rfl, hu⟩⟩
      simp only [view, hu, decide_true, ite_true]
      exact .ret _ _
    · obtain ⟨b, z', e', c', t, h1, h2, h3, h4, h5⟩ := ih q _ hl' rfl
      refine ⟨b, z', e', c', t + 1, Exec.step hg ?_, by simpa using h2, h3, h4, ?_⟩
      · have : ¬ (some u = some (g y)) := fun e => hu (Option.some.inj e).symm
        simp only [view, this, decide_false, Bool.false_eq_true, ite_false]
        exact h1
      · rcases h5 with ⟨hb, hz, ha⟩ | h5
        · refine .inl ⟨hb, hz, ?_⟩
          rintro w ⟨a, b, hm⟩
          rcases List.mem_cons.1 hm with e | hm
          · cases e; exact hu
          · exact ha w ⟨a, b, hm⟩
        · exact .inr h5

theorem probe_spec (E : Emb G S g ρ) {z : ℕ} {a : Fin n} (ha : g z ≠ a) : ∀ (ps : List ℕ),
    (∃ p ∈ ps, ∃ q, G.port (g z) ((p + ρ z) % G.deg (g z)) = some (a, q)) →
    ∀ (e : ℕ) (c : Phys n), Loc G S g ρ c z e → c.marker = some a →
    ∃ t j c', Exec G (probe S z ps e) c t j c' ∧ t + 1 ≤ 2 * ps.length ∧ j ∈ ps ∧
      G.port (g z) ((j + ρ z) % G.deg (g z)) = some (a, c'.ref) ∧ c'.node = a ∧
      c'.marker = some a := by
  intro ps
  induction ps with
  | nil => rintro ⟨p, hp, -⟩; simp at hp
  | cons p ps ih =>
    rintro ⟨j, hj, qj, hjG⟩ e c hl hm
    have hd : 0 < G.deg (g z) := by have := (port_lt hjG).1; omega
    obtain ⟨u, q, hG⟩ := port_ex (G := G) (v := g z) (Nat.mod_lt (p + ρ z) hd)
    have hg := go_exit (op := .null) hl.node hl.ref hG
    rw [← E.deg _ hl.le] at hg
    simp only [markOp, hm] at hg
    by_cases hu : u = a
    · subst hu
      refine ⟨1, p, ⟨u, q, some u⟩, Exec.step hg ?_, by simp only [List.length_cons]; omega, by simp, hG, rfl, rfl⟩
      simp only [view, decide_true, ite_true]
      exact .ret _ _
    · have hj' : j ∈ ps := by
        rcases List.mem_cons.1 hj with rfl | h
        · rw [hG] at hjG; cases hjG; exact absurd rfl hu
        · exact h
      obtain ⟨t, j', c', h1, h2, h3, h4⟩ := ih ⟨j, hj', qj, hjG⟩ p
        ⟨g z, (p + ρ z) % G.deg (g z), some a⟩ ⟨hl.le, rfl, Nat.mod_mod _ _⟩ rfl
      refine ⟨t + 1 + 1, j', c', Exec.step hg ?_, by simp; omega, by simp [h3], h4⟩
      have : ¬ (some a = some u) := fun e => hu (Option.some.inj e).symm
      simp only [view, this, decide_false, Bool.false_eq_true, ite_false]
      exact Exec.step (go_back hG) h1

/-! ## The invariant between two edges -/

/-- The number of explored edges is `(n_S - 1) + J`. -/
def Count (S : PMap) (J : ℕ) : Prop :=
  ∃ D : Finset (ℕ × ℕ), (∀ x p, (x, p) ∈ D ↔ (S.port x p).isSome) ∧ D.card = 2 * (S.L + J)

theorem link_count {v i z j K : ℕ} (hvz : v ≠ z) (h1 : S.port v i = none)
    (h2 : S.port z j = none) (h : ∃ D : Finset (ℕ × ℕ),
      (∀ x p, (x, p) ∈ D ↔ (S.port x p).isSome) ∧ D.card = 2 * K) :
    ∃ D : Finset (ℕ × ℕ), (∀ x p, (x, p) ∈ D ↔ ((S.link v i z j).port x p).isSome) ∧
      D.card = 2 * (K + 1) := by
  obtain ⟨D, hD, hc⟩ := h
  have a : (z, j) ∉ D := by rw [hD, h2]; simp
  have b : (v, i) ∉ insert (z, j) D := by
    rw [Finset.mem_insert, hD, h1]; simp [hvz]
  refine ⟨insert (v, i) (insert (z, j) D), fun x p => ?_, ?_⟩
  · rw [Finset.mem_insert, Finset.mem_insert, hD]
    simp only [PMap.link, Prod.mk.injEq]
    split_ifs with h h' <;> simp [*]
  · rw [Finset.card_insert_of_notMem b, Finset.card_insert_of_notMem a, hc]; omega

/-- The invariant: a partial map of `G`, the robot placed in it, the marker in hand or here. -/
structure Inv (G : MapGraph n) (st : Fin n) (s : St) (c : Phys n) (J : ℕ) (g : ℕ → Fin n)
    (ρ : ℕ → ℕ) : Prop where
  /-- the explored part embeds in `G` -/
  emb : Emb G s.S g ρ
  /-- the node `0` is the start -/
  home : g 0 = st
  /-- the robot knows where it is in the map -/
  loc : Loc G s.S g ρ c s.x s.e
  /-- the marker is carried or lies here -/
  mark : c.marker = none ∨ c.marker = some c.node
  /-- the explored part has a tour -/
  tour : ∃ x l, x ≤ s.S.L ∧ Tour s.S x l
  /-- the number of explored edges -/
  cnt : Count s.S J

theorem Emb.count_le (E : Emb G S g ρ) {J : ℕ} (h : Count S J) :
    S.L + J ≤ (∑ v, G.deg v) / 2 := by
  obtain ⟨D, hD, hc⟩ := h
  have : D.card ≤ (Finset.univ.sigma fun v => Finset.range (G.deg v)).card := by
    refine Finset.card_le_card_of_injOn (fun a => ⟨g a.1, a.2⟩) ?_ ?_
    · rintro ⟨x, p⟩ ha
      obtain ⟨⟨y, q⟩, h⟩ := Option.isSome_iff_exists.1 ((hD x p).1 (by simpa using ha))
      obtain ⟨h1, h2, -⟩ := E.port _ _ _ _ h
      simpa [← E.deg _ h1] using h2
    · rintro ⟨x, p⟩ ha ⟨x', p'⟩ ha' he
      obtain ⟨⟨y, q⟩, h⟩ := Option.isSome_iff_exists.1 ((hD x p).1 (by simpa using ha))
      obtain ⟨⟨y', q'⟩, h'⟩ := Option.isSome_iff_exists.1 ((hD x' p').1 (by simpa using ha'))
      simp only [Sigma.mk.injEq, heq_eq_eq] at he
      rw [E.inj _ (E.port _ _ _ _ h).1 _ (E.port _ _ _ _ h').1 he.1, he.2]
  rw [Finset.card_sigma] at this
  simp only [Finset.card_range] at this
  omega

theorem target_spec (h : ∃ t, Open S t) : Open S (target S) := by
  rw [target, dite_eq_left h]; exact h.choose_spec

theorem tour_spec {x v : ℕ} {l : List (ℕ × ℕ × ℕ)} (h : Tour S x l) (hv : v ≤ S.L) :
    Tour S v (tour S v) := by
  have h' := h.rotate hv
  rw [tour, dite_eq_left h']; exact h'.choose_spec

theorem path_spec (E : Emb G S g ρ) {x v y : ℕ} {l : List (ℕ × ℕ × ℕ)} (h : Tour S x l)
    (hv : v ≤ S.L) (hy : y ≤ S.L) :
    Walk S v (path S v y) y ∧ (path S v y).length ≤ S.L := by
  have h' := (tour_spec h hv).path E.symm hy
  rw [path, dite_eq_left h']; exact h'.choose_spec

theorem grow_tour {v i d x : ℕ} {l : List (ℕ × ℕ × ℕ)} (h : Tour S x l) (hv : v ≤ S.L)
    (h1 : S.port v i = none) (h2 : S.port (S.L + 1) 0 = none) :
    ∃ l', Tour ((S.grow d).link v i (S.L + 1) 0) (S.L + 1) l' := by
  obtain ⟨l, hw, hl, ha⟩ := h.rotate hv
  have a : ((S.grow d).link v i (S.L + 1) 0).port v i = some (S.L + 1, 0) := by simp [PMap.link]
  have b : ((S.grow d).link v i (S.L + 1) 0).port (S.L + 1) 0 = some (v, i) := by
    have : S.L + 1 ≠ v := by omega
    simp [PMap.link, this]
  refine ⟨(0, v, i) :: (l ++ [(i, S.L + 1, 0)]),
    .cons b ((Walk.mono (S := S) (fun x p e h => link_le (S := S.grow d) h1 h2 x p e h) hw).append (.cons a (.nil _))), ?_, ?_⟩
  · simp only [List.length_cons, List.length_append, List.length_nil, PMap.link, PMap.grow]
    omega
  · intro y hy
    simp only [PMap.link, PMap.grow] at hy
    by_cases e : y = S.L + 1
    · exact .inl e
    · right
      rcases ha y (by omega) with rfl | ⟨p, q, hm⟩
      · exact ⟨0, i, by simp⟩
      · exact ⟨p, q, by simp [hm]⟩

/-- **One edge.**  An edge to a known node costs at most `7 (n - 1) + 2` moves, an edge to a new
node at most `3 n`. -/
theorem iter_spec {st : Fin n} {s : St} {c : Phys n} {J : ℕ} (I : Inv G st s c J g ρ)
    (ho : ∃ t, Open s.S t) : ∃ t s' c' J' g' ρ', Exec G (iter s) c t s' c' ∧ 1 ≤ t ∧
      Inv G st s' c' J' g' ρ' ∧
      ((s'.S.L = s.S.L ∧ J' = J + 1 ∧ t ≤ 7 * (n - 1) + 2) ∨
        (s'.S.L = s.S.L + 1 ∧ J' = J ∧ t ≤ 3 * n)) := by
  obtain ⟨S, x, e⟩ := s
  obtain ⟨E, hh, hloc, hmk, ⟨x0, l0, hx0, T0⟩, hcnt⟩ := I
  simp only at E hloc hx0 T0 hcnt ho ⊢
  have hO := target_spec ho
  unfold iter
  simp only
  generalize target S = tt at hO
  obtain ⟨v, i⟩ := tt
  obtain ⟨hv, hi, hvi⟩ := hO
  simp only at hv hi hvi ⊢
  have hL := E.L_lt
  have hi' : i < G.deg (g v) := E.deg v hv ▸ hi
  have hd : 0 < G.deg (g v) := by omega
  have hQp : ∀ (a b : Fin n) mk, (mk = none ∨ mk = some a) →
      (markOp a mk .pick = none ∨ markOp a mk .pick = some b) := by
    rintro a b mk (rfl | rfl) <;> simp [markOp]
  -- walk to `v`
  obtain ⟨hW, hWl⟩ := path_spec E T0 hloc.le hv
  obtain ⟨e1, c1, X1, L1, M1⟩ := walk_spec E .pick (fun mk a => mk = none ∨ mk = some a) hQp
    hW e c hloc hmk
  -- cross the edge, drop the marker, return
  obtain ⟨u, q0, hG⟩ := port_ex (G := G) (v := g v) (Nat.mod_lt (i + ρ v) hd)
  have hq0 := (port_lt hG).2
  have hGi := G.inv _ _ _ _ hG
  have huv : u ≠ g v := G.noLoop _ _ _ _ hG
  have g2 := go_exit (op := .pick) L1.node L1.ref hG
  have hm2 : markOp (g v) c1.marker .pick = none := by
    rcases M1 with h | h <;> simp [markOp, h, L1.node]
  rw [hm2, ← E.deg v hv] at g2
  have g3 := go_back (op := .drop) (mk := none) hG
  have hm3 : markOp u none .drop = some u := by simp [markOp]
  rw [hm3] at g3
  have L3 : Loc G S g ρ ⟨g v, (i + ρ v) % G.deg (g v), some u⟩ v i :=
    ⟨hv, rfl, Nat.mod_mod _ _⟩
  -- search
  obtain ⟨hTw, hTl, hTa⟩ := tour_spec T0 hv
  obtain ⟨b, z, e4, c4, t4, X4, ht4, hm4, L4, hcase⟩ := search_spec E hTw i _ L3 rfl
  have asm : ∀ t s' c', Exec G (afterSearch S v i (b, z, e4)) c4 t s' c' → Exec G
      ((walk S .pick x e (path S x v)).bind fun a =>
        .move .pick (exitNo (S.deg v) a.2 i) fun _ => .move .drop 0 fun _ =>
        (search S v i (tour S v)).bind (afterSearch S v i)) c
      ((path S x v).length + (t4 + t + 1 + 1)) s' c' := fun t s' c' h =>
    X1.bind (Exec.step g2 (Exec.step g3 (X4.bind h)))
  rcases hcase with ⟨rfl, rfl, hns⟩ | ⟨rfl, hzu⟩
  · -- a new node
    have hnew : ∀ y ≤ S.L, g y ≠ u := by
      intro y hy
      rcases hTa y hy with rfl | h
      · exact huv.symm
      · exact hns y h
    have g5 := go_exit (op := .null) L4.node L4.ref hG
    rw [← E.deg _ hv, hm4] at g5
    have hnone : S.port (S.L + 1) 0 = none := by
      cases h : S.port (S.L + 1) 0 with
      | none => rfl
      | some a => have := (E.port _ _ a.1 a.2 h).1; omega
    have hne : z ≠ S.L + 1 := by omega
    have E' := (E.grow q0 hnew).link (v := z) (i := i) (z := S.L + 1) (j := 0)
      (by simp only [PMap.grow]; omega) (by simpa [PMap.grow, hne] using hi)
      (by simp [PMap.grow]) (by simp only [PMap.grow, ite_true]; omega) hne
      (by simp only [Function.update_of_ne hne, Function.update_self, Nat.zero_add,
            Nat.mod_eq_of_lt hq0]; exact hG) hvi hnone
    refine ⟨_, _, _, J, _, _, asm _ _ _ (Exec.step g5 (.ret _ _)), by omega,
      ⟨E', ?_, ⟨?_, ?_, ?_⟩, .inr rfl, ?_, ?_⟩, .inr ⟨rfl, rfl, ?_⟩⟩
    · rw [Function.update_of_ne (by omega)]; exact hh
    · simp [PMap.link, PMap.grow]
    · simp
    · simp
    · obtain ⟨l', h'⟩ := grow_tour (d := G.deg u) T0 hv hvi hnone
      exact ⟨_, l', by simp [PMap.link, PMap.grow], h'⟩
    · have := link_count (S := S.grow (G.deg u)) hne hvi hnone hcnt
      obtain ⟨D, h1, h2⟩ := this
      exact ⟨D, h1, by simp only [PMap.link, PMap.grow]; omega⟩
    · omega
  · -- a known node `z`
    have hzv : v ≠ z := by rintro rfl; exact huv hzu.symm
    have hgz : g z ≠ g v := fun h => hzv (E.inj _ L4.le _ hv h).symm
    subst hzu
    have hz := L4.le
    -- the unexplored exit of `z` at the other end of the edge
    have hjr := unrot_rot (r := ρ z) hq0
    have hjl := unrot_lt (r := ρ z) hq0
    have hjn : S.port z (unrot (G.deg (g z)) q0 (ρ z)) = none := by
      cases h : S.port z (unrot (G.deg (g z)) q0 (ρ z)) with
      | none => rfl
      | some a =>
        obtain ⟨y, q⟩ := a
        obtain ⟨-, -, hy, hq, h5⟩ := E.port _ _ _ _ h
        rw [hjr, hGi] at h5
        simp only [Option.some.injEq, Prod.mk.injEq] at h5
        obtain rfl := E.inj _ hv _ hy h5.1
        have := rot_inj hi' (E.deg _ hv ▸ hq) h5.2
        subst this
        rw [E.symm _ _ _ _ h] at hvi; cases hvi
    -- fetch, carry to `v`, return to `z`
    obtain ⟨W5, hl5⟩ := path_spec E T0 hz hv
    obtain ⟨e5, c5, X5, L5, M5⟩ := walk_spec E .pick (fun mk a => mk = none ∨ mk = some a) hQp
      W5 e4 c4 L4 (.inr (by rw [hm4, L4.node]))
    obtain ⟨W6, hl6⟩ := path_spec E T0 hv hz
    obtain ⟨e6, c6, X6, L6, M6⟩ := walk_spec E .drop
      (fun mk a => mk = some (g v) ∨ (mk = none ∧ a = g v))
      (by rintro a b mk (rfl | ⟨rfl, rfl⟩) <;> simp [markOp]) W6 e5 c5 L5
      (by rcases M5 with h | h
          · exact .inr ⟨h, L5.node⟩
          · exact .inl (by rw [h, L5.node]))
    have hm6 : c6.marker = some (g v) := by
      rcases M6 with h | ⟨-, h⟩
      · exact h
      · exact absurd (L6.node ▸ h) hgz
    -- find the exit
    obtain ⟨t7, j, c7, X7, ht7, hj, hjG, hn7, hm7⟩ := probe_spec E hgz (free S z)
      ⟨unrot (G.deg (g z)) q0 (ρ z), by
        simp only [free, List.mem_filter, List.mem_range, hjn, Option.isNone_none, and_true]
        rw [E.deg _ hz]; exact hjl, _, by rw [hjr]; exact hGi⟩ e6 c6 L6 hm6
    obtain ⟨hj1, hj2⟩ : j < S.deg z ∧ S.port z j = none := by
      simpa [free] using hj
    have hjq := G.simple _ _ _ _ _ _ hjG hGi
    rw [hjq, hGi] at hjG
    simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hjG
    have E' := E.link hv hi hz hj1 hzv (by rw [hjq]; exact hG) hvi hj2
    have hfl : (free S z).length ≤ n - 1 := by
      refine (List.length_filter_le _ _).trans ?_
      rw [List.length_range, E.deg _ hz]; exact deg_le G _
    refine ⟨_, _, _, J + 1, g, ρ, asm _ _ _ (X5.bind (X6.bind (X7.bind (.ret _ _)))), by omega,
      ⟨E', hh, ⟨hv, hn7, ?_⟩, .inr (by rw [hm7, hn7]), ?_, ?_⟩, .inl ⟨rfl, rfl, by omega⟩⟩
    · rw [← hjG]; exact Nat.mod_mod _ _
    · exact ⟨x0, l0, hx0, T0.1.mono (link_le hvi hj2), T0.2⟩
    · exact link_count hzv hvi hj2 hcnt

/-! ## From programs to the runs of the model -/

/-- After `T` steps the robot is in `c`, has made `mo` moves, and still has to run `p`. -/
def At (w : MarkInst) (T : ℕ) (p : Prog St) (c : Phys w.n) (mo : ℕ) : Prop :=
  ∃ h o, markRun dudek w T = ⟨c.node, c.ref, c.marker, h, mo, o, none⟩ ∧
    norm (waiting h (view w.G c)) = norm p

theorem At.step {w : MarkInst} {T mo r : ℕ} {p : Prog St} {c : Phys w.n} {op : MarkerOp}
    {k : MarkView → Prog St} (h : At w T p c mo) (hp : norm p = .move op r k) :
    At w (T + 1) (k (view w.G (go w.G op r c))) (go w.G op r c) (mo + 1) := by
  obtain ⟨hi, o, h1, h2⟩ := h
  rw [hp] at h2
  refine ⟨view w.G c :: hi, o + (if op = .null then 0 else 1), ?_, ?_⟩
  · have h3 : dudek (view w.G c :: hi) = .move op r := by simp only [dudek, h2]
    simp only [view] at h3
    simp only [markRun, h1, markStep, Option.isSome_none, Bool.false_eq_true, ite_false, h3, go]
    rfl
  · simp only [waiting, h2]

theorem At.exec {w : MarkInst} {p : Prog St} {c c' : Phys w.n} {t : ℕ} {a : St}
    (h : Exec w.G p c t a c') : ∀ {T mo : ℕ}, At w T p c mo → At w (T + t) (.ret a) c' (mo + t) := by
  induction h with
  | ret a c => intro T mo h; exact h
  | move op r k c t a c' _ ih =>
    intro T mo h
    have := ih (h.step rfl)
    rwa [show T + 1 + t = T + (t + 1) by omega, show mo + 1 + t = mo + (t + 1) by omega] at this

theorem At.iter {w : MarkInst} {s s' : St} {c c' : Phys w.n} {t T mo : ℕ}
    (ho : ∃ t, Open s.S t) (h : Exec w.G (iter s) c t s' c') (ht : 1 ≤ t)
    (hA : At w T (.ret s) c mo) : At w (T + t) (.ret s') c' (mo + t) := by
  refine At.exec h ?_
  obtain ⟨hi, o, h1, h2⟩ := hA
  refine ⟨hi, o, h1, h2.trans ?_⟩
  rw [norm, ite_eq_left ho]
  generalize MarkerProof.iter s = p at h
  cases h with
  | ret => omega
  | move => rfl

/-- **The exploration ends**, with every exit explored and the moves within the count. -/
theorem loop {w : MarkInst} : ∀ (f : ℕ) {s : St} {c : Phys w.n} {J T mo : ℕ} {g : ℕ → Fin w.n}
    {ρ : ℕ → ℕ}, (∑ v, w.G.deg v) / 2 - (s.S.L + J) ≤ f → Inv w.G w.start s c J g ρ →
    At w T (.ret s) c mo → mo ≤ J * (7 * (w.n - 1) + 2) + s.S.L * (3 * w.n) →
    ∃ s c J T mo g ρ, Inv w.G w.start s c J g ρ ∧ At w T (.ret s) c mo ∧
      mo ≤ J * (7 * (w.n - 1) + 2) + s.S.L * (3 * w.n) ∧ ¬ ∃ t, Open s.S t := by
  intro f
  induction f with
  | zero =>
    intro s c J T mo g ρ hf I hA hb
    by_cases ho : ∃ t, Open s.S t
    · obtain ⟨t, s', c', J', g', ρ', -, -, I', hc⟩ := iter_spec I ho
      have := I'.emb.count_le I'.cnt
      omega
    · exact ⟨s, c, J, T, mo, g, ρ, I, hA, hb, ho⟩
  | succ f ih =>
    intro s c J T mo g ρ hf I hA hb
    by_cases ho : ∃ t, Open s.S t
    · obtain ⟨t, s', c', J', g', ρ', X, ht, I', hc⟩ := iter_spec I ho
      refine ih (by omega) I' (hA.iter ho X ht) ?_
      rcases hc with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> rw [h1, h2, Nat.add_mul, Nat.one_mul] <;>
        omega
    · exact ⟨s, c, J, T, mo, g, ρ, I, hA, hb, ho⟩

/-! ## The finished map -/

/-- `G` with the ports of each node `v` renumbered by the rotation `r v`. -/
def rotate (G : MapGraph n) (r : Fin n → ℕ) : MapGraph n where
  deg := G.deg
  port v p := if p < G.deg v then (G.port v ((p + r v) % G.deg v)).map
    (fun e => (e.1, unrot (G.deg e.1) e.2 (r e.1))) else none
  exists_port v p := by
    by_cases h : p < G.deg v
    · obtain ⟨u, q, h'⟩ := port_ex (G := G) (v := v) (Nat.mod_lt (p + r v) (by omega : 0 < G.deg v))
      simp [h, h']
    · simp [h]
  inv v p u q h := by
    split_ifs at h with hp
    obtain ⟨⟨u', q'⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h
    cases h2
    have hq := (port_lt h1).2
    simp only [unrot_lt hq, ite_true, unrot_rot hq, G.inv _ _ _ _ h1, Option.map_some, rot_unrot hp]
  noLoop v p u q h := by
    split_ifs at h with hp
    obtain ⟨⟨u', q'⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h
    cases h2
    exact G.noLoop _ _ _ _ h1
  simple v p p' u q q' h h' := by
    split_ifs at h with hp
    split_ifs at h' with hp'
    obtain ⟨⟨u1, q1⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨⟨u2, q2⟩, h3, h4⟩ := Option.map_eq_some_iff.1 h'
    cases h2
    simp only [Prod.mk.injEq] at h4
    obtain ⟨rfl, -⟩ := h4
    exact rot_inj hp hp' (G.simple _ _ _ _ _ _ h1 h3)
  connected u v := by
    refine Relation.ReflTransGen.mono ?_ _ _ (G.connected u v)
    rintro a b ⟨p, q, h⟩
    have hp := (port_lt h).1
    exact ⟨unrot (G.deg a) p (r a), unrot (G.deg b) q (r b), by
      simp only [unrot_lt hp, ite_true, unrot_rot hp, h, Option.map_some]⟩

theorem rotate_rotatedBy (G : MapGraph n) (r : Fin n → ℕ) : RotatedBy G (rotate G r) r := by
  refine ⟨rfl, fun v p u q h => ?_⟩
  simp only [rotate] at h
  split_ifs at h with hp
  obtain ⟨⟨u', q'⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h
  cases h2
  rw [h1, unrot_rot (port_lt h1).2]

/-- When no exit is unexplored, every node is explored: the graph is connected. -/
theorem Emb.surj (E : Emb G S g ρ) (ho : ¬ ∃ t, Open S t) (v : Fin n) :
    ∃ x ≤ S.L, g x = v := by
  have h := G.connected (g 0) v
  induction h with
  | refl => exact ⟨0, by omega, rfl⟩
  | @tail a b _ hab ih =>
    obtain ⟨x, hx, rfl⟩ := ih
    obtain ⟨p, q, h⟩ := hab
    have hp := (port_lt h).1
    cases h' : S.port x (unrot (G.deg (g x)) p (ρ x)) with
    | none => exact absurd ⟨(x, _), hx, by rw [E.deg _ hx]; exact unrot_lt hp, h'⟩ ho
    | some e =>
      obtain ⟨-, -, hy, -, h5⟩ := E.port _ _ e.1 e.2 h'
      rw [unrot_rot hp, h] at h5
      simp only [Option.some.injEq, Prod.mk.injEq] at h5
      exact ⟨_, hy, h5.1.symm⟩

theorem finished_map {w : MarkInst} {g : ℕ → Fin w.n} (E : Emb w.G S g ρ) (h0 : g 0 = w.start)
    (ho : ¬ ∃ t, Open S t) : MarkMapOK w S.toMap := by
  choose f hf1 hf2 using E.surj ho
  have hfg : ∀ x ≤ S.L, f (g x) = x := fun x hx => E.inj _ (hf1 _) _ hx (hf2 _)
  refine ⟨rotate w.G (ρ ∘ f), ρ ∘ f, f, rotate_rotatedBy _ _,
    fun a b h => by rw [← hf2 a, h, hf2], ?_, ?_, ?_, ?_⟩
  · ext x
    simp only [PMap.toMap, Finset.mem_range, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨g x, hfg x (by omega)⟩, by rintro ⟨v, rfl⟩; have := hf1 v; omega⟩
  · intro v
    simp only [PMap.toMap, E.deg _ (hf1 v), hf2, rotate]
  · intro v p
    simp only [PMap.toMap, rotate, Function.comp]
    cases h : S.port (f v) p with
    | none =>
      have : ¬ p < w.G.deg v := fun hp =>
        ho ⟨(f v, p), hf1 v, by rw [E.deg _ (hf1 v), hf2]; exact hp, h⟩
      simp [this]
    | some e =>
      obtain ⟨y, q⟩ := e
      obtain ⟨-, hp, hy, hq, h5⟩ := E.port _ _ _ _ h
      rw [E.deg _ (hf1 v), hf2] at hp
      rw [E.deg _ hy] at hq
      rw [hf2] at h5
      simp only [hp, ite_true, h5, Option.map_some, hfg y hy, rot_unrot hq]
  · simp only [PMap.toMap, ← h0, hfg 0 (Nat.zero_le _)]

/-! ## The theorems -/

/-- **The algorithm stops with a right map in every world**, within equation (4) at `k = 1`. -/
theorem dudek_run (w : MarkInst) : ∃ T m, (markRun dudek w T).out = some m ∧ MarkMapOK w m ∧
    (markRun dudek w T).moves + 3 * w.n ^ 2 ≤
      7 * ((∑ v, w.G.deg v) / 2 * w.n) + 3 * w.n := by
  have I0 : Inv w.G w.start ⟨⟨0, fun _ => w.G.deg w.start, fun _ _ => none⟩, 0, 0⟩
      ⟨w.start, 0, none⟩ 0 (fun _ => w.start) (fun _ => 0) := by
    refine ⟨⟨fun x hx y hy _ => ?_, fun _ _ => rfl, fun _ _ _ _ h => by simp at h,
      fun _ _ _ _ h => by simp at h⟩, rfl, ⟨le_rfl, rfl, rfl⟩, .inl rfl,
      ⟨0, [], le_rfl, .nil _, by simp, fun y hy => .inl ?_⟩, ⟨∅, by simp, by simp⟩⟩
    · simp only at hx hy; omega
    · simp only at hy; omega
  have A0 : At w 0 (.ret ⟨⟨0, fun _ => w.G.deg w.start, fun _ _ => none⟩, 0, 0⟩)
      ⟨w.start, 0, none⟩ 0 := ⟨[], 0, rfl, rfl⟩
  obtain ⟨s, c, J, T, mo, g, ρ, I, ⟨h, o, h1, h2⟩, hb, ho⟩ := loop _ le_rfl I0 A0 (by simp)
  have hm := I.emb.count_le I.cnt
  have hL : w.n = s.S.L + 1 := by
    refine le_antisymm ?_ I.emb.L_lt
    choose f hf1 hf2 using I.emb.surj ho
    have := Fintype.card_le_of_injective
      (fun v => (⟨f v, by have := hf1 v; omega⟩ : Fin (s.S.L + 1)))
      fun a b h => by rw [← hf2 a, Fin.mk.inj h, hf2]
    simpa using this
  have h3 : dudek (view w.G c :: h) = .stop s.S.toMap := by
    have h2' : norm (waiting h (view w.G c)) = .ret s := h2.trans (by rw [norm, ite_eq_right ho])
    simp only [dudek, h2']
  simp only [view] at h3
  have h4 : markRun dudek w (T + 1) = ⟨c.node, c.ref, c.marker, view w.G c :: h, mo, o,
      some s.S.toMap⟩ := by
    simp only [markRun, h1, markStep, Option.isSome_none, Bool.false_eq_true, ite_false, h3, view]
  refine ⟨T + 1, _, by rw [h4], finished_map I.emb I.home ho, ?_⟩
  rw [h4]
  simp only
  generalize (∑ v, w.G.deg v) / 2 = m at hm ⊢
  rw [hL] at hb ⊢
  generalize s.S.L = L at hm hb ⊢
  rw [Nat.add_sub_cancel] at hb
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hm
  nlinarith [Nat.zero_le (a * L), Nat.zero_le (J * L), Nat.zero_le (L * L)]

theorem dudek_solves (w : MarkInst) : MarkSolves dudek w := by
  obtain ⟨T, m, h1, h2, -⟩ := dudek_run w
  exact ⟨T, m, h1, h2⟩

/-- **Equation (4), p. 861, at `k = 1`**: at most `7mn - 3n² + 3n` edge traversals. -/
theorem dudek_time (w : MarkInst) : model_marker.time dudek w + 3 * model_marker.size w ^ 2 ≤
    7 * (model_marker.edges w * model_marker.size w) + 3 * model_marker.size w := by
  obtain ⟨T, m, h1, -, h3⟩ := dudek_run w
  have : markTime dudek w = _ := markTime_eq (a := dudek) (w := w) (T := T) (by rw [h1]; rfl)
  show markTime dudek w + 3 * w.n ^ 2 ≤ 7 * ((∑ v, w.G.deg v) / 2 * w.n) + 3 * w.n
  rw [this]; exact h3

/-- At most `7 m n` edge traversals. -/
theorem dudek_time_le (w : MarkInst) :
    model_marker.time dudek w ≤ 7 * (model_marker.edges w * model_marker.size w) := by
  have h := dudek_time w
  have hn : 1 ≤ model_marker.size w := by
    show 1 ≤ w.n
    have := w.start.isLt; omega
  nlinarith

/-- The source's mechanical steps (p. 861: edge traversals and marker operations): at most
`14 m n` until the stop. -/
theorem dudek_mechanical_steps_le (w : MarkInst) :
    markTime dudek w + (markRun dudek w (markHalt dudek w)).ops ≤
      14 * (model_marker.edges w * model_marker.size w) := by
  have h1 := dudek_time_le w
  have h2 := markOps_le dudek w (markHalt dudek w)
  change markTime dudek w ≤ _ at h1
  change _ ≤ markTime dudek w at h2
  omega

/-- **Row `_0`, [Dudek1991Robotic]**: one robot with one marker maps every world in `O(m n)`
moves. -/
theorem Dudek1991Robotic_marker_0_at_model :
    Claims.map_construction.obligation_Dudek1991Robotic_marker_0 model_marker
      model_marker_assumptions := by
  refine ⟨dudek, 1, ⟨instK2, trivial, trivial⟩, trivial, trivial,
    ⟨⟨7, fun w _ => (dudek_time_le w).trans (Nat.le_add_right _ _)⟩, fun w _ => ?_⟩,
    fun w _ => dudek_solves w⟩
  obtain ⟨T, m, h1, -⟩ := dudek_run w
  exact ⟨T, by rw [h1]; rfl⟩

end MobilityMatters.Survey.MapConstruction.MarkerProof
