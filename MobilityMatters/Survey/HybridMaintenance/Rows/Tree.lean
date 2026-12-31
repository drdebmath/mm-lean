module

public import MobilityMatters.Survey.HybridMaintenance.Models.Assumptions.Tree
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Order.WellFounded
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Hybrid Maintenance, variant `tree`: one robot maintains a tree of tiles ([Wang2026Tree], Theorem 2)

| source | Lean name | status |
|---|---|---|
| [Wang2026Tree] Theorem 2, p.7 (row `obligation_Wang2026Tree_tree_0`) | `obligation_Wang2026Tree_tree_0_at_model` | PROVED as the existential row over `model_tree`, with another algorithm than the paper's (see below) |
| [Wang2026Tree] algorithm DTM and Lemmas 1 to 5, pp.4-7 | none | NOT STATED (the paper omits their proofs, p.2) |
| [Wang2026Tree] Theorem 1, p.4 | none | NOT STATED (a property of trajectories, no bound on `time`; ruling on #868) |

## The algorithm

The row asks for some one-robot finite automaton that solves Dynamic Tree Maintenance on every
admitted world. `columnAlgo` has 13 states and works as follows.

* **Walk** (`up`, `down R F`). Move to a tile of the column on the left if there is one, otherwise
  up the column to its top, then down to its bottom. On the way down, remember in `R` whether some
  tile has a neighbour in the column on the right, and in `F` whether some tile is faulty.
* **Shift** (`goS`, `carry`, `climb`), when `R` holds at the bottom: lift the top tile of the column
  and place it in the column on the right, on a node where the structure stays connected.
* **Rotate** (`goR`, `lifted`, `post`, `sink`, `drop`), when only `F` holds. Then the structure is
  one vertical column. Lift its top tile. If it is faulty, discard it; otherwise place it below the
  bottom tile.

Connectivity holds at every round, whatever the fault schedule (`inv_run`). After the last fault
every round lowers a lexicographic rank until the structure is one column with no faulty tile, and
from then on the robot only walks (`step_all`, `eventually_clean`).

## Declared deviations from the paper

* **Not the paper's algorithm.** DTM exchanges a faulty tile for a leaf and so keeps the rest of the
  tree in place. `columnAlgo` rebuilds the structure as a vertical column, which is an acyclic
  configuration, as the goal of §2.2 (p.3) asks. DTM itself is not formalised.
* While tiles are shifted the structure may contain cycles. The goal asks for an acyclic
  configuration "within finite time", and for connectivity at every time (§2.2, p.3).
* The model, its goal and its admitted worlds are those of `Models/Tree.lean` (#825), unchanged. No
  case is excluded and no hypothesis is added.
-/

namespace MobilityMatters.Survey.HybridMaintenance.RowsTree

open MobilityMatters.Formalization
open MobilityMatters.Survey.HybridMaintenance.Models
open MobilityMatters.Survey.HybridMaintenance.Models.Tree

/-! ## Connected sets of nodes -/

/-- Adjacency of the nodes `(x, y)` and `(u, v)` of the triangular grid, in coordinates. -/
def A (x y u v : ℤ) : Prop :=
  (u = x ∧ v = y + 1) ∨ (u = x + 1 ∧ v = y) ∨ (u = x + 1 ∧ v = y - 1) ∨
    (u = x ∧ v = y - 1) ∨ (u = x - 1 ∧ v = y) ∨ (u = x - 1 ∧ v = y + 1)

/-- Adjacency in coordinates is symmetric. -/
theorem A_symm {x y u v : ℤ} (h : A x y u v) : A u v x y := by
  unfold A at *; omega

/-- The node above is adjacent. -/
theorem A_up (x y : ℤ) : A x y x (y + 1) := Or.inl ⟨rfl, rfl⟩

/-- The node below is adjacent. -/
theorem A_down (x y : ℤ) : A x y x (y - 1) := Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))

/-- One step of the grid, in coordinates. -/
theorem step_iff (a b : Node) : Step a b ↔ A a.1 a.2 b.1 b.2 := by
  obtain ⟨x, y⟩ := a
  obtain ⟨u, v⟩ := b
  constructor
  · rintro ⟨d, hd⟩
    cases d <;> simp only [Dir.vec, Prod.mk_add_mk, Prod.mk.injEq] at hd <;> unfold A <;>
      simp only <;> omega
  · intro h
    unfold A at h
    simp only at h
    rcases h with h | h | h | h | h | h
    · exact ⟨.up, by simp only [Dir.vec, Prod.mk_add_mk, Prod.mk.injEq]; omega⟩
    · exact ⟨.upRight, by simp only [Dir.vec, Prod.mk_add_mk, Prod.mk.injEq]; omega⟩
    · exact ⟨.rightDown, by simp only [Dir.vec, Prod.mk_add_mk, Prod.mk.injEq]; omega⟩
    · exact ⟨.down, by simp only [Dir.vec, Prod.mk_add_mk, Prod.mk.injEq]; omega⟩
    · exact ⟨.leftDown, by simp only [Dir.vec, Prod.mk_add_mk, Prod.mk.injEq]; omega⟩
    · exact ⟨.leftUp, by simp only [Dir.vec, Prod.mk_add_mk, Prod.mk.injEq]; omega⟩

/-- Adjacency in `Grid`, in coordinates. -/
theorem grid_iff (a b : Node) : Grid.Adj a b ↔ A a.1 a.2 b.1 b.2 := by
  unfold Grid
  rw [SimpleGraph.fromRel_adj, step_iff, step_iff]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · exact A_symm h
  · intro h
    refine ⟨?_, Or.inl h⟩
    rintro rfl
    unfold A at h
    omega

/-- A step between two adjacent nodes of the set `P`. -/
def Lk (P : ℤ → ℤ → Prop) (a b : Node) : Prop := P a.1 a.2 ∧ P b.1 b.2 ∧ A a.1 a.2 b.1 b.2

/-- The set `P` of nodes is connected in the grid. -/
def Conn (P : ℤ → ℤ → Prop) : Prop :=
  ∀ a b : Node, P a.1 a.2 → P b.1 b.2 → Relation.ReflTransGen (Lk P) a b

/-- The set `P` with the node `(x, y)` added. -/
def ins (x y : ℤ) (P : ℤ → ℤ → Prop) : ℤ → ℤ → Prop := fun u v => (u = x ∧ v = y) ∨ P u v

/-- Adding a node that is already in the set changes nothing. -/
theorem ins_mem {P : ℤ → ℤ → Prop} {x y : ℤ} (h : P x y) : ins x y P = P := by
  funext u v
  apply propext
  constructor
  · rintro (⟨rfl, rfl⟩ | h')
    · exact h
    · exact h'
  · exact Or.inr

/-- A connected set stays connected when a node outside is replaced by a node `(x', y')` that is
equal or adjacent to all its neighbours in the set. -/
theorem conn_swap {P : ℤ → ℤ → Prop} {x y x' y' : ℤ} (hC : Conn (ins x y P)) (hn : ¬ P x y)
    (hq : ∀ u v, P u v → A x y u v → (u = x' ∧ v = y') ∨ A u v x' y') :
    Conn (ins x' y' P) := by
  classical
  let g : Node → Node := fun a => if a = (x, y) then (x', y') else a
  have gr : g (x, y) = (x', y') := by simp [g]
  have gp : ∀ a : Node, P a.1 a.2 → g a = a := by
    intro a ha
    have : a ≠ (x, y) := by
      rintro rfl
      exact hn ha
    simp [g, this]
  have one : ∀ a : Node, P a.1 a.2 → A x y a.1 a.2 →
      a = (x', y') ∨ (Lk (ins x' y' P) a (x', y') ∧ Lk (ins x' y' P) (x', y') a) := by
    intro a ha hA
    rcases hq _ _ ha hA with h | h
    · exact Or.inl (Prod.ext h.1 h.2)
    · exact Or.inr ⟨⟨Or.inr ha, Or.inl ⟨rfl, rfl⟩, h⟩, ⟨Or.inl ⟨rfl, rfl⟩, Or.inr ha, A_symm h⟩⟩
  have key : ∀ a b : Node, Lk (ins x y P) a b →
      Relation.ReflTransGen (Lk (ins x' y' P)) (g a) (g b) := by
    rintro a b ⟨ha, hb, hab⟩
    rcases ha with ha | ha
    · obtain rfl : a = (x, y) := Prod.ext ha.1 ha.2
      rcases hb with hb | hb
      · obtain rfl : b = (x, y) := Prod.ext hb.1 hb.2
        exact .refl
      · rw [gr, gp b hb]
        rcases one b hb hab with h | h
        · rw [h]
        · exact .single h.2
    · rcases hb with hb | hb
      · obtain rfl : b = (x, y) := Prod.ext hb.1 hb.2
        rw [gr, gp a ha]
        rcases one a ha (A_symm hab) with h | h
        · rw [h]
        · exact .single h.1
      · rw [gp a ha, gp b hb]
        exact .single ⟨Or.inr ha, Or.inr hb, hab⟩
  have path : ∀ a b : Node, Relation.ReflTransGen (Lk (ins x y P)) a b →
      Relation.ReflTransGen (Lk (ins x' y' P)) (g a) (g b) := by
    intro a b h
    induction h with
    | refl => exact .refl
    | tail _ h ih => exact ih.trans (key _ _ h)
  have pre : ∀ a : Node, ins x' y' P a.1 a.2 → ∃ b : Node, ins x y P b.1 b.2 ∧ g b = a := by
    rintro a (h | h)
    · exact ⟨(x, y), Or.inl ⟨rfl, rfl⟩, by rw [gr]; exact (Prod.ext h.1 h.2).symm⟩
    · exact ⟨a, Or.inr h, gp a h⟩
  intro a b ha hb
  obtain ⟨a', ha', rfl⟩ := pre a ha
  obtain ⟨b', hb', rfl⟩ := pre b hb
  exact path _ _ (hC a' b' ha' hb')

/-- A connected set stays connected when a neighbour of one of its nodes is added. -/
theorem conn_ins {P : ℤ → ℤ → Prop} {x y x' y' : ℤ} (hC : Conn P) (hp : P x y)
    (hA : A x y x' y') : Conn (ins x' y' P) := by
  have lift : ∀ a b : Node, Relation.ReflTransGen (Lk P) a b →
      Relation.ReflTransGen (Lk (ins x' y' P)) a b := fun a b h =>
    Relation.ReflTransGen.mono (fun _ _ h => ⟨Or.inr h.1, Or.inr h.2.1, h.2.2⟩) _ _ h
  have e1 : Lk (ins x' y' P) (x, y) (x', y') := ⟨Or.inr hp, Or.inl ⟨rfl, rfl⟩, hA⟩
  have e2 : Lk (ins x' y' P) (x', y') (x, y) := ⟨Or.inl ⟨rfl, rfl⟩, Or.inr hp, A_symm hA⟩
  rintro a b (ha | ha) (hb | hb)
  · obtain rfl : a = (x', y') := Prod.ext ha.1 ha.2
    obtain rfl : b = (x', y') := Prod.ext hb.1 hb.2
    exact .refl
  · obtain rfl : a = (x', y') := Prod.ext ha.1 ha.2
    exact (Relation.ReflTransGen.single e2).trans (lift _ _ (hC (x, y) b hp hb))
  · obtain rfl : b = (x', y') := Prod.ext hb.1 hb.2
    exact (lift _ _ (hC a (x, y) ha hp)).trans (.single e1)
  · exact lift _ _ (hC a b ha hb)

/-- A property that holds at one node of a connected set and passes to neighbours holds on the
whole set. -/
theorem conn_closed {P K : ℤ → ℤ → Prop} {x y : ℤ} (hC : Conn P) (hp : P x y) (hk : K x y)
    (hs : ∀ u v u' v', P u v → K u v → P u' v' → A u v u' v' → K u' v') :
    ∀ u v, P u v → K u v := by
  intro u v huv
  have h := hC (x, y) (u, v) hp huv
  have : ∀ b : Node, Relation.ReflTransGen (Lk P) (x, y) b → K b.1 b.2 := by
    intro b h
    induction h with
    | refl => exact hk
    | tail _ h ih => exact hs _ _ _ _ h.1 ih h.2.1 h.2.2
  exact this _ h

/-- Tiles at distinct nodes of one column span no cycle. -/
theorem acyclic_column {α : Type} (p : α → Node) (hinj : Function.Injective p) (x : ℤ)
    (hx : ∀ a, (p a).1 = x) : (Grid.comap p).IsAcyclic := by
  rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
  have main : ∀ a b : α, (p b).2 = (p a).2 + 1 →
      ¬ ((Grid.comap p).deleteEdges {s(a, b)}).Reachable a b := by
    intro a b hab hr
    rw [SimpleGraph.reachable_iff_reflTransGen] at hr
    have : ∀ c, Relation.ReflTransGen ((Grid.comap p).deleteEdges {s(a, b)}).Adj a c →
        (p c).2 ≤ (p a).2 := by
      intro c h
      induction h with
      | refl => exact le_rfl
      | @tail c d _ h ih =>
        rw [SimpleGraph.deleteEdges_adj, SimpleGraph.comap_adj, grid_iff] at h
        obtain ⟨h1, h2⟩ := h
        by_contra hd
        have e1 := hx a
        have e2 := hx b
        have e3 := hx c
        have e4 := hx d
        unfold A at h1
        have hc : c = a := hinj (Prod.ext (by omega) (by omega))
        have hd' : d = b := hinj (Prod.ext (by omega) (by omega))
        exact h2 (by simp [hc, hd'])
    have := this b hr
    omega
  intro a b h
  rw [SimpleGraph.comap_adj, grid_iff] at h
  have e1 := hx a
  have e2 := hx b
  rw [SimpleGraph.isBridge_iff]
  unfold A at h
  have : (p b).2 = (p a).2 + 1 ∨ (p a).2 = (p b).2 + 1 := by omega
  rcases this with h | h
  · exact main a b h
  · intro hr
    refine main b a h ?_
    rw [Sym2.eq_swap]
    exact hr.symm

/-! ## The algorithm -/

/-- The 13 states of the robot. -/
inductive St
  | up
  | down (R F : Bool)
  | goS | goR | carry | climb | lifted | sink | drop | post
  deriving DecidableEq, Fintype

/-- The transition function: the next state and the action, from the state and the view. -/
def dl : St → View → St × Action
  | .up, v =>
    if v.nbr .leftUp = true then (.up, .move .leftUp)
    else if v.nbr .leftDown = true then (.up, .move .leftDown)
    else if v.nbr .up = true then (.up, .move .up)
    else (.down false false, .stay)
  | .down R F, v =>
    if v.nbr .leftUp = true then (.up, .move .leftUp)
    else if v.nbr .leftDown = true then (.up, .move .leftDown)
    else if v.nbr .down = true then
      (.down (R || (v.nbr .upRight || v.nbr .rightDown)) (F || decide (v.here = some true)),
        .move .down)
    else if (R || (v.nbr .upRight || v.nbr .rightDown)) = true then (.goS, .stay)
    else if (F || decide (v.here = some true)) = true then (.goR, .stay)
    else (.up, .stay)
  | .goS, v => if v.nbr .up = true then (.goS, .move .up) else (.carry, .lift)
  | .goR, v => if v.nbr .up = true then (.goR, .move .up) else (.lifted, .lift)
  | .carry, v =>
    if v.nbr .rightDown = true then (.climb, .move .upRight)
    else if v.nbr .upRight = true then (.climb, .move .rightDown)
    else (.carry, .move .down)
  | .climb, v => if v.here.isSome = true then (.climb, .move .up) else (.up, .place)
  | .lifted, v => if v.carrying = some true then (.post, .discard) else (.sink, .move .down)
  | .sink, v => if v.nbr .down = true then (.sink, .move .down) else (.drop, .move .down)
  | .drop, _ => (.up, .place)
  | .post, v => if v.nbr .down = true then (.up, .move .down) else (.post, .stay)

/-- The numbering of the states. -/
noncomputable def enc : St ≃ Fin (Fintype.card St) := Fintype.equivFin St

/-- **The algorithm**, as a finite automaton of the model. -/
noncomputable def columnAlgo : Algo where
  k := Fintype.card St
  q0 := enc .up
  δ := fun q v => (enc (dl (enc.symm q) v).1, (dl (enc.symm q) v).2)

variable {n : ℕ}

/-- The view of the robot in the configuration `c` when `f` marks the faulty tiles. -/
def vw (f : Fin n → Bool) (c : Config n) : View where
  here := (c.tileAt c.robot).map f
  nbr d := (c.tileAt (c.robot + d.vec)).isSome
  carrying := c.carry.map f

/-- One round, when `f` marks the faulty tiles. -/
def stp (f : Fin n → Bool) (q : St) (c : Config n) : St × Config n :=
  ((dl q (vw f c)).1, c.apply (dl q (vw f c)).2)

/-- The run with the states not numbered. -/
def srun (w : World) : ℕ → St × Config w.n
  | 0 => (.up, init w)
  | t + 1 => stp (w.faultyAt t) (srun w t).1 (srun w t).2

/-- The run of the model is the run `srun`. -/
theorem run_eq (w : World) (t : ℕ) :
    run columnAlgo w t = (enc (srun w t).1, (srun w t).2) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have e : run columnAlgo w (t + 1) =
        (enc (dl (enc.symm (run columnAlgo w t).1) (view w t (run columnAlgo w t).2)).1,
          (run columnAlgo w t).2.apply
            (dl (enc.symm (run columnAlgo w t).1) (view w t (run columnAlgo w t).2)).2) := rfl
    rw [e, ih]
    simp only [Equiv.symm_apply_apply]
    rfl

/-! ## Posed tiles, views and actions -/

/-- A posed tile is on the node `(u, v)`. -/
def T (c : Config n) (u v : ℤ) : Prop := ∃ i, c.posed i ∧ c.pos i = (u, v)

/-- What `tileAt` finds is a posed tile on the node. -/
theorem tileAt_some {c : Config n} {v : Node} {i : Fin n} (h : c.tileAt v = some i) :
    c.posed i ∧ c.pos i = v := by
  have := List.find?_some h
  simp only [decide_eq_true_eq] at this
  exact ⟨⟨this.1, this.2.1⟩, this.2.2⟩

/-- `tileAt` finds a tile exactly on the nodes of posed tiles. -/
theorem tileAt_isSome (c : Config n) (v : Node) : (c.tileAt v).isSome = true ↔ T c v.1 v.2 := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 h
    exact ⟨i, tileAt_some hi⟩
  · rintro ⟨i, hi, hv⟩
    unfold Config.tileAt
    rw [List.find?_isSome]
    exact ⟨i, List.mem_finRange i, by simpa using ⟨hi.1, hi.2, hv⟩⟩

/-- The view of a neighbour is `true` exactly when a posed tile is on it. -/
theorem nbr_iff (f : Fin n → Bool) (c : Config n) (d : Dir) :
    (vw f c).nbr d = true ↔ T c (c.robot.1 + d.vec.1) (c.robot.2 + d.vec.2) :=
  tileAt_isSome c _

/-- The view of the neighbour `U`, in coordinates. -/
theorem nbr_up (f : Fin n → Bool) (c : Config n) :
    (vw f c).nbr .up = true ↔ T c c.robot.1 (c.robot.2 + 1) := by
  rw [nbr_iff]; simp [Dir.vec]

/-- The view of the neighbour `UR`, in coordinates. -/
theorem nbr_upRight (f : Fin n → Bool) (c : Config n) :
    (vw f c).nbr .upRight = true ↔ T c (c.robot.1 + 1) c.robot.2 := by
  rw [nbr_iff]; simp [Dir.vec]

/-- The view of the neighbour `RD`, in coordinates. -/
theorem nbr_rightDown (f : Fin n → Bool) (c : Config n) :
    (vw f c).nbr .rightDown = true ↔ T c (c.robot.1 + 1) (c.robot.2 - 1) := by
  rw [nbr_iff]; simp [Dir.vec, sub_eq_add_neg]

/-- The view of the neighbour `D`, in coordinates. -/
theorem nbr_down (f : Fin n → Bool) (c : Config n) :
    (vw f c).nbr .down = true ↔ T c c.robot.1 (c.robot.2 - 1) := by
  rw [nbr_iff]; simp [Dir.vec, sub_eq_add_neg]

/-- The view of the neighbour `LD`, in coordinates. -/
theorem nbr_leftDown (f : Fin n → Bool) (c : Config n) :
    (vw f c).nbr .leftDown = true ↔ T c (c.robot.1 - 1) c.robot.2 := by
  rw [nbr_iff]; simp [Dir.vec, sub_eq_add_neg]

/-- The view of the neighbour `LU`, in coordinates. -/
theorem nbr_leftUp (f : Fin n → Bool) (c : Config n) :
    (vw f c).nbr .leftUp = true ↔ T c (c.robot.1 - 1) (c.robot.2 + 1) := by
  rw [nbr_iff]; simp [Dir.vec, sub_eq_add_neg]

/-- The configuration `c` with the robot moved to `(x, y)`. -/
def mv (c : Config n) (x y : ℤ) : Config n := { c with robot := (x, y) }

/-- The move `U`, in coordinates. -/
theorem ap_up (c : Config n) : c.apply (.move .up) = mv c c.robot.1 (c.robot.2 + 1) := by
  simp [Config.apply, mv, Dir.vec, Prod.ext_iff]
/-- The move `UR`, in coordinates. -/
theorem ap_upRight (c : Config n) : c.apply (.move .upRight) = mv c (c.robot.1 + 1) c.robot.2 := by
  simp [Config.apply, mv, Dir.vec, Prod.ext_iff]
/-- The move `RD`, in coordinates. -/
theorem ap_rightDown (c : Config n) :
    c.apply (.move .rightDown) = mv c (c.robot.1 + 1) (c.robot.2 - 1) := by
  simp [Config.apply, mv, Dir.vec, Prod.ext_iff, sub_eq_add_neg]
/-- The move `D`, in coordinates. -/
theorem ap_down (c : Config n) : c.apply (.move .down) = mv c c.robot.1 (c.robot.2 - 1) := by
  simp [Config.apply, mv, Dir.vec, Prod.ext_iff, sub_eq_add_neg]
/-- The move `LD`, in coordinates. -/
theorem ap_leftDown (c : Config n) : c.apply (.move .leftDown) = mv c (c.robot.1 - 1) c.robot.2 := by
  simp [Config.apply, mv, Dir.vec, Prod.ext_iff, sub_eq_add_neg]
/-- The move `LU`, in coordinates. -/
theorem ap_leftUp (c : Config n) :
    c.apply (.move .leftUp) = mv c (c.robot.1 - 1) (c.robot.2 + 1) := by
  simp [Config.apply, mv, Dir.vec, Prod.ext_iff, sub_eq_add_neg]

/-- The configuration after the tile `i` is lifted. -/
def lf (c : Config n) (i : Fin n) : Config n := { c with carry := some i }

/-- The configuration after the carried tile `i` is placed on the robot's node. -/
def pl (c : Config n) (i : Fin n) : Config n :=
  { c with carry := none, pos := Function.update c.pos i c.robot }

/-- The configuration after the carried tile `i` is discarded. -/
def dc (c : Config n) (i : Fin n) : Config n :=
  { c with carry := none, gone := Function.update c.gone i true }

/-- A robot that carries nothing and stands on a posed tile lifts that tile. -/
theorem ap_lift {c : Config n} (hc : c.carry = none) (hr : T c c.robot.1 c.robot.2) :
    ∃ i, c.posed i ∧ c.pos i = c.robot ∧ c.apply .lift = lf c i := by
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 ((tileAt_isSome c c.robot).2 hr)
  refine ⟨i, (tileAt_some hi).1, (tileAt_some hi).2, ?_⟩
  simp only [Config.apply, hc, hi, lf]

/-- `tileAt` finds nothing on a robot node without a posed tile. -/
theorem tileAt_none {c : Config n} (hr : ¬ T c c.robot.1 c.robot.2) :
    c.tileAt c.robot = none := by
  rw [← tileAt_isSome] at hr
  simpa using hr

/-- A robot on a node without a posed tile places the tile it carries. -/
theorem ap_place {c : Config n} {i : Fin n} (hc : c.carry = some i)
    (hr : ¬ T c c.robot.1 c.robot.2) : c.apply .place = pl c i := by
  simp only [Config.apply, hc, tileAt_none hr, pl]

/-- A robot on a node without a posed tile discards the tile it carries. -/
theorem ap_discard {c : Config n} {i : Fin n} (hc : c.carry = some i)
    (hr : ¬ T c c.robot.1 c.robot.2) : c.apply .discard = dc c i := by
  simp only [Config.apply, hc, tileAt_none hr, dc]

/-! ## The invariant -/

/-- What holds in every state: posed tiles are on distinct nodes, the tiles stay between the columns
`L` and `M`, only faulty tiles are discarded, and the carried tile is not discarded. -/
structure Base (f : Fin n → Bool) (L M : ℤ) (c : Config n) : Prop where
  inj : ∀ i j, c.posed i → c.posed j → c.pos i = c.pos j → i = j
  box : ∀ i, L ≤ (c.pos i).1 ∧ (c.pos i).1 ≤ M
  gone : ∀ i, c.gone i = true → f i = true
  cg : ∀ i, c.carry = some i → c.gone i = false

/-- The node `(x, y)` has a tile next to it in the column on its left. -/
def Lf (c : Config n) (x y : ℤ) : Prop := T c (x - 1) (y + 1) ∨ T c (x - 1) y

/-- The node `(x, y)` has a tile next to it in the column on its right. -/
def Rt (c : Config n) (x y : ℤ) : Prop := T c (x + 1) y ∨ T c (x + 1) (y - 1)

/-- All nodes of the column `x` from `y` to `z` carry posed tiles. -/
def Ct (c : Config n) (x y z : ℤ) : Prop := ∀ w, y ≤ w → w ≤ z → T c x w

/-- The posed tiles are exactly the nodes of the column `x` from `a` to `b`. -/
def Seg (c : Config n) (x a b : ℤ) : Prop := ∀ u v, T c u v ↔ u = x ∧ a ≤ v ∧ v ≤ b

/-- All posed tiles are in the column `x`, and contiguous from `a` upwards. -/
def Ln (c : Config n) (x a : ℤ) : Prop := ∀ u v, T c u v → u = x ∧ a ≤ v ∧ Ct c x a v

/-- Some posed tile is faulty. -/
def Fp (f : Fin n → Bool) (c : Config n) : Prop := ∃ j, c.posed j ∧ f j = true

/-- The part of the invariant that depends on the state. -/
def Inv (f : Fin n → Bool) (M : ℤ) (c : Config n) : St → Prop
  | .up => c.carry = none ∧ Conn (T c) ∧ T c c.robot.1 c.robot.2
  | .down R F => c.carry = none ∧ Conn (T c) ∧ T c c.robot.1 c.robot.2 ∧
      (∀ z, c.robot.2 < z → Ct c c.robot.1 c.robot.2 z → ¬ Lf c c.robot.1 z) ∧
      (R = false → ∀ z, c.robot.2 < z → Ct c c.robot.1 c.robot.2 z → ¬ Rt c c.robot.1 z) ∧
      (R = true → ∃ z, c.robot.2 < z ∧ Ct c c.robot.1 c.robot.2 z ∧ Rt c c.robot.1 z) ∧
      (F = true → Fp f c)
  | .goS => c.carry = none ∧ Conn (T c) ∧ T c c.robot.1 c.robot.2 ∧
      (∀ z, c.robot.2 ≤ z → Ct c c.robot.1 c.robot.2 z → ¬ Lf c c.robot.1 z) ∧
      ∃ z, Rt c c.robot.1 z ∧
        ∀ w, (z ≤ w ∧ w ≤ c.robot.2) ∨ (c.robot.2 ≤ w ∧ w ≤ z) → T c c.robot.1 w
  | .goR => c.carry = none ∧ Conn (T c) ∧ T c c.robot.1 c.robot.2 ∧
      (∃ a, Ln c c.robot.1 a) ∧ Fp f c
  | .carry => ∃ i, c.carry = some i ∧ (c.pos i).1 = c.robot.1 ∧
      Conn (ins c.robot.1 c.robot.2 (T c)) ∧
      (T c c.robot.1 c.robot.2 ∨ (¬ T c c.robot.1 c.robot.2 ∧
        ¬ T c c.robot.1 (c.robot.2 + 1) ∧ ¬ Lf c c.robot.1 c.robot.2)) ∧
      ∃ z, z ≤ c.robot.2 ∧ (∀ w, z ≤ w → w < c.robot.2 → T c c.robot.1 w) ∧ Rt c c.robot.1 z
  | .climb => ∃ i, c.carry = some i ∧ (c.pos i).1 + 1 = c.robot.1 ∧ c.robot.1 ≤ M ∧
      Conn (ins c.robot.1 c.robot.2 (T c))
  | .lifted => ∃ i a, c.carry = some i ∧ c.pos i = c.robot ∧
      Seg c c.robot.1 a (c.robot.2 - 1) ∧ Conn (ins c.robot.1 c.robot.2 (T c)) ∧
      (f i = true ∨ Fp f c)
  | .sink => ∃ i a b, c.carry = some i ∧ c.pos i = (c.robot.1, b + 1) ∧ Seg c c.robot.1 a b ∧
      a ≤ c.robot.2 ∧ c.robot.2 ≤ b ∧ Conn (T c) ∧ Fp f c
  | .drop => ∃ i a b, c.carry = some i ∧ c.pos i = (c.robot.1, b + 1) ∧ Seg c c.robot.1 a b ∧
      c.robot.2 = a - 1 ∧ a ≤ b ∧ Conn (ins c.robot.1 c.robot.2 (T c)) ∧ Fp f c
  | .post => c.carry = none ∧ (∃ a, Seg c c.robot.1 a (c.robot.2 - 1)) ∧
      Conn (ins c.robot.1 c.robot.2 (T c))

/-- The state is one of the walk, or the one after a discard. -/
def isW : St → Prop
  | .up => True
  | .down _ _ => True
  | .post => True
  | _ => False

/-- The final configurations: the robot walks, every faulty tile is discarded and the posed tiles
are in one column. -/
def Clean (f : Fin n → Bool) (q : St) (c : Config n) : Prop :=
  isW q ∧ (∀ i, f i = true → c.gone i = true) ∧ ∃ x, ∀ u v, T c u v → u = x

/-! ## The rank -/

/-- The state holds information that a fault has outdated. -/
def Stale (f : Fin n → Bool) (c : Config n) : St → Prop
  | .down _ F => F = false ∧ ¬ ∀ j, c.posed j → (c.pos j).1 = c.robot.1 →
      c.robot.2 < (c.pos j).2 → Ct c c.robot.1 c.robot.2 (c.pos j).2 → f j = false
  | .sink => ∃ i, c.carry = some i ∧ f i = true
  | .drop => ∃ i, c.carry = some i ∧ f i = true
  | _ => False

/-- The sum of the distances of the tiles to the column `M`. -/
def P1 (M : ℤ) (c : Config n) : ℕ := ∑ i, (M - (c.pos i).1).toNat

/-- The number of tiles that are not discarded. -/
def P2 (c : Config n) : ℕ := (Finset.univ.filter fun i => c.gone i = false).card

open Classical in
/-- The set of the non-faulty tiles that are higher than some faulty tile not yet discarded. -/
noncomputable def S3 (f : Fin n → Bool) (c : Config n) : Finset (Fin n) :=
  Finset.univ.filter fun i => c.gone i = false ∧ f i = false ∧
    ∃ j, c.gone j = false ∧ f j = true ∧ (c.pos j).2 < (c.pos i).2

/-- The potential: it changes only when a tile is placed or discarded. -/
noncomputable def Phi (f : Fin n → Bool) (M : ℤ) (c : Config n) : ℕ :=
  (n + 1) * (P1 M c + P2 c) + (S3 f c).card

/-- A bound on the heights of the tiles. -/
def BB (c : Config n) : ℕ := ∑ i, (c.pos i).2.natAbs

/-- First component of the rank inside one potential: the part of the algorithm. -/
def gg : St → ℕ
  | .post => 2
  | .up => 1
  | .down _ _ => 1
  | _ => 0

/-- Second component: the column of the walking robot. -/
def xp (L x : ℤ) : St → ℕ
  | .up => (x - L).toNat
  | .down _ _ => (x - L).toNat
  | _ => 0

/-- Third component: the phase. -/
def ph : St → ℕ
  | .up => 2
  | .down _ _ => 1
  | .goS => 4
  | .goR => 4
  | .lifted => 3
  | .carry => 2
  | .sink => 2
  | .climb => 1
  | .drop => 1
  | .post => 0

/-- Fourth component: the distance to walk in the column, for tiles of height at most `B`. -/
def dd (B : ℕ) (y : ℤ) : St → ℕ
  | .up => ((B : ℤ) + 2 - y).toNat
  | .goS => ((B : ℤ) + 2 - y).toNat
  | .goR => ((B : ℤ) + 2 - y).toNat
  | .climb => ((B : ℤ) + 2 - y).toNat
  | .down _ _ => ((B : ℤ) + 2 + y).toNat
  | .carry => ((B : ℤ) + 2 + y).toNat
  | .sink => ((B : ℤ) + 2 + y).toNat
  | _ => 0

open Classical in
/-- The rank, ordered lexicographically. -/
noncomputable def rank (f : Fin n → Bool) (L M : ℤ) (q : St) (c : Config n) :
    ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ :=
  toLex (if Stale f c q then 1 else 0, toLex (Phi f M c, toLex (gg q,
    toLex (xp L c.robot.1 q, toLex (ph q, dd (BB c) c.robot.2 q)))))

/-- The rank decreases when no information gets outdated and the other components decrease. -/
theorem rank_lt {f : Fin n → Bool} {L M : ℤ} {q q' : St} {c c' : Config n}
    (hs : Stale f c' q' → Stale f c q)
    (h : Phi f M c' < Phi f M c ∨ Phi f M c' = Phi f M c ∧ (gg q' < gg q ∨ gg q' = gg q ∧
      (xp L c'.robot.1 q' < xp L c.robot.1 q ∨ xp L c'.robot.1 q' = xp L c.robot.1 q ∧
      (ph q' < ph q ∨ ph q' = ph q ∧ dd (BB c') c'.robot.2 q' < dd (BB c) c.robot.2 q)))) :
    rank f L M q' c' < rank f L M q c := by
  unfold rank
  simp only [Prod.Lex.toLex_lt_toLex]
  by_cases h1 : Stale f c' q'
  · rw [ite_eq_left h1, ite_eq_left (hs h1)]
    exact Or.inr ⟨rfl, h⟩
  · rw [ite_eq_right h1]
    by_cases h2 : Stale f c q
    · rw [ite_eq_left h2]
      exact Or.inl Nat.zero_lt_one
    · rw [ite_eq_right h2]
      exact Or.inr ⟨rfl, h⟩

/-- The rank decreases when outdated information is dropped. -/
theorem rank_lt_stale {f : Fin n → Bool} {L M : ℤ} {q q' : St} {c c' : Config n}
    (hs' : ¬ Stale f c' q') (hs : Stale f c q) : rank f L M q' c' < rank f L M q c := by
  unfold rank
  simp only [Prod.Lex.toLex_lt_toLex]
  rw [ite_eq_right hs', ite_eq_left hs]
  exact Or.inl Nat.zero_lt_one

/-- Posed tiles have height at most `BB c` in absolute value. -/
theorem T_y {c : Config n} {x y : ℤ} (h : T c x y) : -(BB c : ℤ) ≤ y ∧ y ≤ BB c := by
  obtain ⟨i, _, hi⟩ := h
  have : (c.pos i).2.natAbs ≤ BB c :=
    Finset.single_le_sum (f := fun i => (c.pos i).2.natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
  rw [hi] at this
  simp only at this
  omega

/-- Posed tiles are between the columns `L` and `M`. -/
theorem T_x {f : Fin n → Bool} {L M : ℤ} {c : Config n} {x y : ℤ} (hB : Base f L M c)
    (h : T c x y) : L ≤ x ∧ x ≤ M := by
  obtain ⟨i, _, hi⟩ := h
  have := hB.box i
  rw [hi] at this
  exact this

/-- The set `S3` has at most `n` tiles. -/
theorem S3_card_le (f : Fin n → Bool) (c : Config n) : (S3 f c).card ≤ n := by
  simpa using Finset.card_le_univ (S3 f c)

/-- The potential decreases when `P1 + P2` decreases, whatever happens to `S3`. -/
theorem Phi_lt_of {f : Fin n → Bool} {M : ℤ} {c c' : Config n}
    (h : P1 M c' + P2 c' < P1 M c + P2 c) : Phi f M c' < Phi f M c := by
  have h1 := S3_card_le f c'
  have h2 := Nat.mul_le_mul_left (n + 1) (Nat.succ_le_of_lt h)
  rw [Nat.succ_eq_add_one, Nat.mul_add (n + 1) (P1 M c' + P2 c') 1] at h2
  unfold Phi
  omega

/-! ## Effect of the tile actions -/

/-- Lifting the tile under the robot removes exactly the robot's node from the posed tiles. -/
theorem T_lf {f : Fin n → Bool} {L M : ℤ} {c : Config n} {i : Fin n} (hB : Base f L M c)
    (hc : c.carry = none) (hi : c.posed i) (hp : c.pos i = c.robot) (u v : ℤ) :
    T (lf c i) u v ↔ T c u v ∧ ¬ (u = c.robot.1 ∧ v = c.robot.2) := by
  constructor
  · rintro ⟨j, hj, hjp⟩
    have hj' : c.posed j := ⟨by simp [hc], hj.2⟩
    refine ⟨⟨j, hj', hjp⟩, ?_⟩
    rintro ⟨rfl, rfl⟩
    have : i = j := hB.inj i j hi hj' (hp.trans hjp.symm)
    exact hj.1 (by simp [lf, this])
  · rintro ⟨⟨j, hj, hjp⟩, hne⟩
    refine ⟨j, ⟨?_, hj.2⟩, hjp⟩
    intro h
    have : i = j := by simpa [lf] using h
    subst this
    rw [hp] at hjp
    exact hne ⟨by rw [hjp], by rw [hjp]⟩

/-- Lifting keeps the state-independent invariant. -/
theorem Base_lf {f : Fin n → Bool} {L M : ℤ} {c : Config n} {i : Fin n} (hB : Base f L M c)
    (hc : c.carry = none) (hi : c.posed i) : Base f L M (lf c i) where
  inj j k hj hk h := hB.inj j k ⟨by simp [hc], hj.2⟩ ⟨by simp [hc], hk.2⟩ h
  box := hB.box
  gone := hB.gone
  cg j hj := by
    have : i = j := by simpa [lf] using hj
    exact this ▸ hi.2

/-- Placing adds exactly the robot's node to the posed tiles. -/
theorem T_pl {f : Fin n → Bool} {L M : ℤ} {c : Config n} {i : Fin n} (hB : Base f L M c)
    (hc : c.carry = some i) : T (pl c i) = ins c.robot.1 c.robot.2 (T c) := by
  funext u v
  apply propext
  constructor
  · rintro ⟨j, hj, hjp⟩
    by_cases hij : j = i
    · subst hij
      have : c.robot = (u, v) := by simpa [pl] using hjp
      exact Or.inl ⟨by rw [this], by rw [this]⟩
    · refine Or.inr ⟨j, ⟨?_, hj.2⟩, by simpa [pl, hij] using hjp⟩
      rw [hc]
      intro h
      exact hij (Option.some.inj h).symm
  · rintro (⟨rfl, rfl⟩ | ⟨j, hj, hjp⟩)
    · exact ⟨i, ⟨by simp [pl], hB.cg i hc⟩, by simp [pl]⟩
    · have hij : j ≠ i := by
        rintro rfl
        exact hj.1 hc
      exact ⟨j, ⟨by simp [pl], hj.2⟩, by simpa [pl, hij] using hjp⟩

/-- Placing on a free node between the columns `L` and `M` keeps the state-independent invariant. -/
theorem Base_pl {f : Fin n → Bool} {L M : ℤ} {c : Config n} {i : Fin n} (hB : Base f L M c)
    (hc : c.carry = some i) (hr : ¬ T c c.robot.1 c.robot.2)
    (hx : L ≤ c.robot.1 ∧ c.robot.1 ≤ M) : Base f L M (pl c i) where
  inj j k hj hk h := by
    have aux : ∀ j, (pl c i).posed j → j ≠ i → c.posed j := by
      intro j hj hij
      refine ⟨?_, hj.2⟩
      rw [hc]
      intro h
      exact hij (Option.some.inj h).symm
    by_cases h1 : j = i <;> by_cases h2 : k = i
    · rw [h1, h2]
    · exfalso
      subst h1
      have h' : c.robot = c.pos k := by simpa [pl, h2] using h
      exact hr ⟨k, aux k hk h2, h'.symm⟩
    · exfalso
      subst h2
      have h' : c.pos j = c.robot := by simpa [pl, h1] using h
      exact hr ⟨j, aux j hj h1, h'⟩
    · exact hB.inj j k (aux j hj h1) (aux k hk h2) (by simpa [pl, h1, h2] using h)
  box j := by
    by_cases h1 : j = i
    · subst h1
      simpa [pl] using hx
    · simpa [pl, h1] using hB.box j
  gone := hB.gone
  cg j hj := by simp [pl] at hj

/-- Discarding the carried tile does not change the posed tiles. -/
theorem T_dc {c : Config n} {i : Fin n} (hc : c.carry = some i) : T (dc c i) = T c := by
  funext u v
  apply propext
  constructor
  · rintro ⟨j, hj, hjp⟩
    have hij : j ≠ i := by
      rintro rfl
      have := hj.2
      simp [dc] at this
    refine ⟨j, ⟨?_, by simpa [dc, hij] using hj.2⟩, hjp⟩
    rw [hc]
    intro h
    exact hij (Option.some.inj h).symm
  · rintro ⟨j, hj, hjp⟩
    have hij : j ≠ i := by
      rintro rfl
      exact hj.1 hc
    exact ⟨j, ⟨by simp [dc], by simpa [dc, hij] using hj.2⟩, hjp⟩

/-- Discarding a faulty tile keeps the state-independent invariant. -/
theorem Base_dc {f : Fin n → Bool} {L M : ℤ} {c : Config n} {i : Fin n} (hB : Base f L M c)
    (hc : c.carry = some i) (hf : f i = true) : Base f L M (dc c i) where
  inj j k hj hk h := by
    have aux : ∀ j, (dc c i).posed j → c.posed j := by
      intro j hj
      have hij : j ≠ i := by
        rintro rfl
        have := hj.2
        simp [dc] at this
      refine ⟨?_, by simpa [dc, hij] using hj.2⟩
      rw [hc]
      intro h
      exact hij (Option.some.inj h).symm
    exact hB.inj j k (aux j hj) (aux k hk) h
  box := hB.box
  gone j hj := by
    by_cases hij : j = i
    · rw [hij]; exact hf
    · exact hB.gone j (by simpa [dc, hij] using hj)
  cg j hj := by simp [dc] at hj

/-- Discarding lowers the potential. -/
theorem Phi_dc {f : Fin n → Bool} {L M : ℤ} {c : Config n} {i : Fin n} (hB : Base f L M c)
    (hc : c.carry = some i) : Phi f M (dc c i) < Phi f M c := by
  apply Phi_lt_of
  have h1 : P1 M (dc c i) = P1 M c := rfl
  have h2 : P2 (dc c i) < P2 c := by
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hB.cg i hc⟩, fun h => ?_⟩
      have := (Finset.mem_filter.1 h).2
      simp [dc] at this
    · intro j hj
      have hj' := (Finset.mem_filter.1 hj).2
      refine Finset.mem_filter.2 ⟨Finset.mem_univ j, ?_⟩
      by_cases hij : j = i
      · subst hij
        simp [dc] at hj'
      · simpa [dc, hij] using hj'
  omega

/-- Placing the carried tile one column further right lowers the potential. -/
theorem Phi_pl_shift {f : Fin n → Bool} {L M : ℤ} {c : Config n} {i : Fin n}
    (_hB : Base f L M c) (hx : (c.pos i).1 + 1 = c.robot.1) (hM : c.robot.1 ≤ M) :
    Phi f M (pl c i) < Phi f M c := by
  apply Phi_lt_of
  have h2 : P2 (pl c i) = P2 c := rfl
  have h1 : P1 M (pl c i) < P1 M c := by
    apply Finset.sum_lt_sum
    · intro j _
      by_cases hij : j = i
      · subst hij
        simp only [pl, Function.update_self]
        omega
      · simp [pl, hij]
    · refine ⟨i, Finset.mem_univ i, ?_⟩
      simp only [pl, Function.update_self]
      omega
  omega

/-- Placing a non-faulty top tile below a column with a faulty tile lowers the potential. -/
theorem Phi_pl_rotate {f : Fin n → Bool} {L M : ℤ} {c : Config n} {i : Fin n} {a b : ℤ}
    (hB : Base f L M c) (hc : c.carry = some i) (hp : c.pos i = (c.robot.1, b + 1))
    (hS : Seg c c.robot.1 a b) (hy : c.robot.2 = a - 1) (hf : f i = false) (hj : Fp f c) :
    Phi f M (pl c i) < Phi f M c := by
  have h2 : P2 (pl c i) = P2 c := rfl
  have h1 : P1 M (pl c i) = P1 M c := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : j = i
    · subst hij
      simp [pl, hp]
    · simp [pl, hij]
  have ht : ∀ j, c.gone j = false → f j = true → c.posed j := by
    intro j hg hfj
    refine ⟨?_, hg⟩
    rw [hc]
    intro h
    rw [Option.some.inj h, hfj] at hf
    exact absurd hf (by decide)
  have hh : ∀ j, c.posed j → a ≤ (c.pos j).2 ∧ (c.pos j).2 ≤ b := by
    intro j hj
    exact ((hS _ _).1 ⟨j, hj, rfl⟩).2
  have h3 : (S3 f (pl c i)).card < (S3 f c).card := by
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨i, ?_, ?_⟩
      · obtain ⟨j, hj, hfj⟩ := hj
        simp only [S3, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨hB.cg i hc, hf, j, hj.2, hfj, ?_⟩
        have := hh j hj
        rw [hp]
        simp only
        omega
      · simp only [S3, Finset.mem_filter, Finset.mem_univ, true_and]
        rintro ⟨_, _, j, hg, hfj, hlt⟩
        have hij : j ≠ i := by
          rintro rfl
          rw [hfj] at hf
          exact absurd hf (by decide)
        have := hh j (ht j hg hfj)
        simp only [pl, Function.update_self, Function.update_of_ne hij] at hlt
        omega
    · intro k hk
      simp only [S3, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      obtain ⟨hg, hfk, j, hgj, hfj, hlt⟩ := hk
      have hij : j ≠ i := by
        rintro rfl
        rw [hfj] at hf
        exact absurd hf (by decide)
      refine ⟨hg, hfk, j, hgj, hfj, ?_⟩
      have := hh j (ht j hgj hfj)
      by_cases hki : k = i
      · subst hki
        simp only [pl, Function.update_self, Function.update_of_ne hij] at hlt
        omega
      · simpa only [pl, Function.update_of_ne hij, Function.update_of_ne hki] using hlt
  unfold Phi
  rw [h1, h2]
  omega

/-! ## One round -/

/-- What one round from the state `q` and the configuration `c` to `p` guarantees. -/
def Good (f : Fin n → Bool) (L M : ℤ) (q : St) (c : Config n) (p : St × Config n) : Prop :=
  (Base f L M p.2 ∧ Inv f M p.2 p.1) ∧
    (Clean f q c ∨ rank f L M p.1 p.2 < rank f L M q c) ∧ (Clean f q c → Clean f p.1 p.2)

/-- Moving the robot keeps the state-independent invariant. -/
theorem Base_mv {f : Fin n → Bool} {L M : ℤ} {c : Config n} (hB : Base f L M c) (x y : ℤ) :
    Base f L M (mv c x y) := ⟨hB.inj, hB.box, hB.gone, hB.cg⟩

/-- A move that keeps the invariant and lowers the rank, between two states of the walk or from a
state outside of it. -/
theorem good_mv {f : Fin n → Bool} {L M : ℤ} {q q' : St} {c : Config n} {x y : ℤ}
    (hB : Base f L M c) (hI : Inv f M (mv c x y) q') (hw : isW q → isW q')
    (hs : Stale f (mv c x y) q' → Stale f c q)
    (h : gg q' < gg q ∨ gg q' = gg q ∧
      (xp L x q' < xp L c.robot.1 q ∨ xp L x q' = xp L c.robot.1 q ∧
      (ph q' < ph q ∨ ph q' = ph q ∧ dd (BB c) y q' < dd (BB c) c.robot.2 q))) :
    Good f L M q c (q', mv c x y) :=
  ⟨⟨Base_mv hB x y, hI⟩, Or.inr (rank_lt hs (Or.inr ⟨rfl, h⟩)), fun h => ⟨hw h.1, h.2⟩⟩

/-- One round from the state `up`. -/
theorem good_up {f : Fin n → Bool} {L M : ℤ} {c : Config n} (hB : Base f L M c)
    (hI : Inv f M c .up) : Good f L M .up c (stp f .up c) := by
  obtain ⟨hc, hC, hr⟩ := hI
  have b0 := T_x hB hr
  have y0 := T_y hr
  by_cases h1 : T c (c.robot.1 - 1) (c.robot.2 + 1)
  · have e : stp f .up c = (.up, mv c (c.robot.1 - 1) (c.robot.2 + 1)) := by
      simp only [stp, dl, (nbr_leftUp f c).2 h1, ap_leftUp, ↓reduceIte]
    rw [e]
    have b1 := T_x hB h1
    refine good_mv hB ⟨hc, hC, h1⟩ id id ?_
    simp only [gg, xp, ph, dd, true_and]
    omega
  by_cases h2 : T c (c.robot.1 - 1) c.robot.2
  · have e : stp f .up c = (.up, mv c (c.robot.1 - 1) c.robot.2) := by
      simp only [stp, dl, mt (nbr_leftUp f c).1 h1, (nbr_leftDown f c).2 h2, ap_leftDown,
        Bool.false_eq_true, ↓reduceIte]
    rw [e]
    have b1 := T_x hB h2
    refine good_mv hB ⟨hc, hC, h2⟩ id id ?_
    simp only [gg, xp, ph, dd, true_and]
    omega
  by_cases h3 : T c c.robot.1 (c.robot.2 + 1)
  · have e : stp f .up c = (.up, mv c c.robot.1 (c.robot.2 + 1)) := by
      simp only [stp, dl, mt (nbr_leftUp f c).1 h1, mt (nbr_leftDown f c).1 h2,
        (nbr_up f c).2 h3, ap_up, Bool.false_eq_true, ↓reduceIte]
    rw [e]
    have y1 := T_y h3
    refine good_mv hB ⟨hc, hC, h3⟩ id id ?_
    simp only [gg, xp, ph, dd, true_and]
    omega
  · have e : stp f .up c = (.down false false, c) := by
      simp only [stp, dl, mt (nbr_leftUp f c).1 h1, mt (nbr_leftDown f c).1 h2,
        mt (nbr_up f c).1 h3, Bool.false_eq_true, ↓reduceIte]
      rfl
    rw [e]
    have nc : ∀ z, c.robot.2 < z → ¬ Ct c c.robot.1 c.robot.2 z := fun z hz h =>
      h3 (h _ (by omega) (by omega))
    refine ⟨⟨hB, hc, hC, hr, fun z hz h => absurd h (nc z hz),
      fun _ z hz h => absurd h (nc z hz), fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, Or.inr (rank_lt ?_ (Or.inr ⟨rfl, ?_⟩)),
      fun h => ⟨trivial, h.2⟩⟩
    · rintro ⟨_, h⟩
      exact (h fun j _ _ hz h => absurd h (nc _ hz)).elim
    · simp only [gg, xp, ph, dd, true_and]
      omega

/-- The robot sees a faulty tile on its node exactly when a posed faulty tile is there. -/
theorem here_iff {f : Fin n → Bool} {L M : ℤ} {c : Config n} (hB : Base f L M c) :
    (vw f c).here = some true ↔ ∃ i, c.posed i ∧ c.pos i = c.robot ∧ f i = true := by
  constructor
  · intro h
    simp only [vw, Option.map_eq_some_iff] at h
    obtain ⟨i, hi, hf⟩ := h
    exact ⟨i, (tileAt_some hi).1, (tileAt_some hi).2, hf⟩
  · rintro ⟨i, hi, hp, hf⟩
    have : T c c.robot.1 c.robot.2 := ⟨i, hi, hp⟩
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 ((tileAt_isSome c c.robot).2 this)
    have hj' := tileAt_some hj
    have : j = i := hB.inj j i hj'.1 hi (hj'.2.trans hp.symm)
    simp [vw, hj, this, hf]

/-- One round from the states `down R F`. -/
theorem good_down {f : Fin n → Bool} {L M : ℤ} {c : Config n} {R F : Bool} (hB : Base f L M c)
    (hI : Inv f M c (.down R F)) : Good f L M (.down R F) c (stp f (.down R F) c) := by
  obtain ⟨hc, hC, hr, hL, hR0, hR1, hF⟩ := hI
  have b0 := T_x hB hr
  have y0 := T_y hr
  by_cases h1 : T c (c.robot.1 - 1) (c.robot.2 + 1)
  · have e : stp f (.down R F) c = (.up, mv c (c.robot.1 - 1) (c.robot.2 + 1)) := by
      simp only [stp, dl, (nbr_leftUp f c).2 h1, ap_leftUp, ↓reduceIte]
    rw [e]
    have b1 := T_x hB h1
    refine good_mv hB ⟨hc, hC, h1⟩ id False.elim ?_
    simp only [gg, xp, ph, dd, true_and]
    omega
  by_cases h2 : T c (c.robot.1 - 1) c.robot.2
  · have e : stp f (.down R F) c = (.up, mv c (c.robot.1 - 1) c.robot.2) := by
      simp only [stp, dl, mt (nbr_leftUp f c).1 h1, (nbr_leftDown f c).2 h2, ap_leftDown,
        Bool.false_eq_true, ↓reduceIte]
    rw [e]
    have b1 := T_x hB h2
    refine good_mv hB ⟨hc, hC, h2⟩ id False.elim ?_
    simp only [gg, xp, ph, dd, true_and]
    omega
  have hl : ¬ Lf c c.robot.1 c.robot.2 := fun h => h.elim h1 h2
  have hL' : ∀ z, c.robot.2 ≤ z → Ct c c.robot.1 c.robot.2 z → ¬ Lf c c.robot.1 z := by
    intro z hz h
    rcases hz.eq_or_lt with rfl | hz
    · exact hl
    · exact hL z hz h
  obtain ⟨R', hR'⟩ : ∃ R', R' = (R || ((vw f c).nbr .upRight || (vw f c).nbr .rightDown)) :=
    ⟨_, rfl⟩
  obtain ⟨F', hF'⟩ : ∃ F', F' = (F || decide ((vw f c).here = some true)) := ⟨_, rfl⟩
  have r1 : R' = true ↔ R = true ∨ Rt c c.robot.1 c.robot.2 := by
    rw [hR', Bool.or_eq_true, Bool.or_eq_true, nbr_upRight, nbr_rightDown]
    rfl
  have f1 : F' = true ↔ F = true ∨ ∃ i, c.posed i ∧ c.pos i = c.robot ∧ f i = true := by
    rw [hF', Bool.or_eq_true, decide_eq_true_iff, here_iff hB]
  have r2 : R' = false → ∀ z, c.robot.2 ≤ z → Ct c c.robot.1 c.robot.2 z →
      ¬ Rt c c.robot.1 z := by
    intro h z hz hz'
    have hn : ¬ (R = true ∨ Rt c c.robot.1 c.robot.2) := by
      rw [← r1, h]; decide
    rcases hz.eq_or_lt with rfl | hz
    · exact fun h => hn (Or.inr h)
    · exact hR0 (by simpa using fun h => hn (Or.inl h)) z hz hz'
  have r3 : R' = true → ∃ z, c.robot.2 ≤ z ∧ Ct c c.robot.1 c.robot.2 z ∧ Rt c c.robot.1 z := by
    intro h
    rcases r1.1 h with h | h
    · obtain ⟨z, h1, h2⟩ := hR1 h
      exact ⟨z, h1.le, h2⟩
    · refine ⟨c.robot.2, le_rfl, fun w h1 h2 => ?_, h⟩
      obtain rfl : w = c.robot.2 := le_antisymm h2 h1
      exact hr
  have f2 : F' = true → Fp f c := by
    intro h
    rcases f1.1 h with h | ⟨i, h1, _, h3⟩
    · exact hF h
    · exact ⟨i, h1, h3⟩
  have f3 : F' = false → ¬ Stale f c (.down R F) → ∀ j, c.posed j → (c.pos j).1 = c.robot.1 →
      c.robot.2 ≤ (c.pos j).2 → Ct c c.robot.1 c.robot.2 (c.pos j).2 → f j = false := by
    intro h hs j hj hx hy hct
    have hn : ¬ (F = true ∨ ∃ i, c.posed i ∧ c.pos i = c.robot ∧ f i = true) := by
      rw [← f1, h]; decide
    rcases hy.eq_or_lt with hy | hy
    · have : ¬ f j = true := fun h => hn (Or.inr ⟨j, hj, Prod.ext hx hy.symm, h⟩)
      simpa using this
    · have hF0 : F = false := by simpa using fun h => hn (Or.inl h)
      by_contra hfj
      exact hs ⟨hF0, fun h => hfj (h j hj hx hy hct)⟩
  by_cases h3 : T c c.robot.1 (c.robot.2 - 1)
  · have e : stp f (.down R F) c = (.down R' F', mv c c.robot.1 (c.robot.2 - 1)) := by
      simp only [stp, dl, mt (nbr_leftUp f c).1 h1, mt (nbr_leftDown f c).1 h2,
        (nbr_down f c).2 h3, ap_down, hR', hF', Bool.false_eq_true, ↓reduceIte]
    rw [e]
    have y1 := T_y h3
    have ctd : ∀ z, Ct c c.robot.1 (c.robot.2 - 1) z → Ct c c.robot.1 c.robot.2 z :=
      fun z h w h1 h2 => h w (by omega) h2
    refine good_mv hB ⟨hc, hC, h3, ?_, ?_, ?_, f2⟩ id ?_ ?_
    · intro z hz h
      exact hL' z (by simp only [mv] at hz; omega) (ctd z h)
    · intro h0 z hz h
      exact r2 h0 z (by simp only [mv] at hz; omega) (ctd z h)
    · intro h0
      obtain ⟨z, hz, hz1, hz2⟩ := r3 h0
      refine ⟨z, by simp only [mv]; omega, ?_, hz2⟩
      intro w hw1 hw2
      by_cases hw : w = c.robot.2 - 1
      · rw [hw]; exact h3
      · exact hz1 w (by simp only [mv] at hw1; omega) hw2
    · rintro ⟨h0, hs⟩
      by_contra hs'
      refine hs fun j hj hx hy hct => f3 h0 hs' j hj hx ?_ (ctd _ hct)
      simp only [mv] at hy
      omega
    · simp only [gg, xp, ph, dd, true_and]
      omega
  · by_cases hRt : R' = true
    · have e : stp f (.down R F) c = (.goS, c) := by
        simp only [stp, dl, mt (nbr_leftUp f c).1 h1, mt (nbr_leftDown f c).1 h2,
        mt (nbr_down f c).1 h3, ← hR', hRt, Bool.false_eq_true, ↓reduceIte]
        rfl
      rw [e]
      obtain ⟨z, hz, hz1, hz2⟩ := r3 hRt
      have ncl : ¬ Clean f (.down R F) c := by
        rintro ⟨_, _, x, hx⟩
        have e1 := hx _ _ hr
        rcases hz2 with h | h <;> have e2 := hx _ _ h <;> omega
      refine ⟨⟨hB, hc, hC, hr, hL', z, hz2, ?_⟩, Or.inr (rank_lt False.elim (Or.inr ⟨rfl, ?_⟩)),
        fun h => absurd h ncl⟩
      · rintro w (hw | hw)
        · have hw' : z ≤ w ∧ w ≤ c.robot.2 := hw
          obtain rfl : w = c.robot.2 := by omega
          exact hr
        · exact hz1 w hw.1 hw.2
      · simp only [gg]
        omega
    have hR'0 : R' = false := by simpa using hRt
    have line : Ln c c.robot.1 c.robot.2 := by
      refine conn_closed (K := fun u v => u = c.robot.1 ∧ c.robot.2 ≤ v ∧
        Ct c c.robot.1 c.robot.2 v) hC hr ⟨rfl, le_rfl, fun w h1 h2 => ?_⟩ ?_
      · obtain rfl : w = c.robot.2 := le_antisymm h2 h1
        exact hr
      · rintro u v u' v' _ ⟨rfl, hv, hct⟩ hT hA
        have hnl := hL' v hv hct
        have hnr := r2 hR'0 v hv hct
        rcases hA with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · refine ⟨rfl, by omega, fun w h1 h2 => ?_⟩
          by_cases hw : w = v + 1
          · rw [hw]; exact hT
          · exact hct w h1 (by omega)
        · exact absurd (Or.inl hT) hnr
        · exact absurd (Or.inr hT) hnr
        · by_cases hv' : v = c.robot.2
          · rw [hv'] at hT
            exact absurd hT h3
          · exact ⟨rfl, by omega, fun w h1 h2 => hct w h1 (by omega)⟩
        · exact absurd (Or.inr hT) hnl
        · exact absurd (Or.inl hT) hnl
    by_cases hFt : F' = true
    · have e : stp f (.down R F) c = (.goR, c) := by
        simp only [stp, dl, mt (nbr_leftUp f c).1 h1, mt (nbr_leftDown f c).1 h2,
        mt (nbr_down f c).1 h3, ← hR', hRt, ← hF', hFt, Bool.false_eq_true, ↓reduceIte]
        rfl
      rw [e]
      have ncl : ¬ Clean f (.down R F) c := by
        rintro ⟨_, hg, _⟩
        obtain ⟨j, hj, hfj⟩ := f2 hFt
        have := hj.2
        rw [hg j hfj] at this
        exact absurd this (by decide)
      refine ⟨⟨hB, hc, hC, hr, ⟨_, line⟩, f2 hFt⟩, Or.inr (rank_lt False.elim (Or.inr ⟨rfl, ?_⟩)),
        fun h => absurd h ncl⟩
      simp only [gg]
      omega
    · have e : stp f (.down R F) c = (.up, c) := by
        simp only [stp, dl, mt (nbr_leftUp f c).1 h1, mt (nbr_leftDown f c).1 h2,
        mt (nbr_down f c).1 h3, ← hR', hRt, ← hF', hFt, Bool.false_eq_true, ↓reduceIte]
        rfl
      rw [e]
      refine ⟨⟨hB, hc, hC, hr⟩, ?_, fun h => ⟨trivial, h.2⟩⟩
      by_cases hs : Stale f c (.down R F)
      · exact Or.inr (rank_lt_stale id hs)
      · left
        refine ⟨trivial, fun i hi => ?_, c.robot.1, fun u v h => (line u v h).1⟩
        by_contra hg
        have hp : c.posed i := ⟨by simp [hc], by simpa using hg⟩
        obtain ⟨l1, l2, l3⟩ := line _ _ ⟨i, hp, rfl⟩
        have := f3 (by simpa using hFt) hs i hp l1 l2 l3
        rw [hi] at this
        exact absurd this (by decide)

/-- One round from the state `goS`. -/
theorem good_goS {f : Fin n → Bool} {L M : ℤ} {c : Config n} (hB : Base f L M c)
    (hI : Inv f M c .goS) : Good f L M .goS c (stp f .goS c) := by
  obtain ⟨hc, hC, hr, hL, z, hz, hz1⟩ := hI
  by_cases h1 : T c c.robot.1 (c.robot.2 + 1)
  · have e : stp f .goS c = (.goS, mv c c.robot.1 (c.robot.2 + 1)) := by
      simp only [stp, dl, (nbr_up f c).2 h1, ap_up, ↓reduceIte]
    rw [e]
    have y1 := T_y h1
    refine good_mv hB ⟨hc, hC, h1, ?_, z, hz, ?_⟩ id id ?_
    · intro w hw h
      simp only [mv] at hw h ⊢
      refine hL w (by omega) fun v h2 h3 => ?_
      by_cases hv : v = c.robot.2
      · rw [hv]; exact hr
      · exact h v (by omega) h3
    · intro w hw
      simp only [mv] at hw ⊢
      by_cases hv : w = c.robot.2 + 1
      · rw [hv]; exact h1
      · exact hz1 w (by omega)
    · simp only [gg, xp, ph, dd, true_and]
      omega
  · obtain ⟨i, hi, hp, hl⟩ := ap_lift hc hr
    have e : stp f .goS c = (.carry, lf c i) := by
      simp only [stp, dl, mt (nbr_up f c).1 h1, hl, Bool.false_eq_true, ↓reduceIte]
    rw [e]
    have hT := T_lf hB hc hi hp
    have hzy : z ≤ c.robot.2 := by
      by_contra h
      exact h1 (hz1 _ (by omega))
    have hl' := hL _ le_rfl fun w h1 h2 => by
      obtain rfl : w = c.robot.2 := le_antisymm h2 h1
      exact hr
    have hins : ins c.robot.1 c.robot.2 (T (lf c i)) = T c := by
      funext u v
      apply propext
      unfold ins
      rw [hT]
      constructor
      · rintro (⟨rfl, rfl⟩ | h)
        · exact hr
        · exact h.1
      · intro h
        by_cases h' : u = c.robot.1 ∧ v = c.robot.2
        · exact Or.inl h'
        · exact Or.inr ⟨h, h'⟩
    refine ⟨⟨Base_lf hB hc hi, i, rfl, congrArg Prod.fst hp, ?_, Or.inr ⟨?_, ?_, ?_⟩, z, hzy, ?_, ?_⟩,
      Or.inr (rank_lt False.elim (Or.inr ⟨rfl, ?_⟩)), fun h => h.1.elim⟩
    · show Conn (ins c.robot.1 c.robot.2 (T (lf c i)))
      rw [hins]; exact hC
    · exact fun h => ((hT _ _).1 h).2 ⟨rfl, rfl⟩
    · exact fun h => h1 ((hT _ _).1 h).1
    · rintro (h | h)
      · exact hl' (Or.inl ((hT _ _).1 h).1)
      · exact hl' (Or.inr ((hT _ _).1 h).1)
    · intro w h2 h3
      have h3' : w < c.robot.2 := h3
      exact (hT _ _).2 ⟨hz1 w (Or.inl ⟨h2, h3'.le⟩), fun h => by omega⟩
    · have hne : c.robot.1 + 1 ≠ c.robot.1 := by omega
      rcases hz with h | h
      · exact Or.inl ((hT _ _).2 ⟨h, fun h' => hne h'.1⟩)
      · exact Or.inr ((hT _ _).2 ⟨h, fun h' => hne h'.1⟩)
    · simp only [gg, xp, ph, true_and]
      omega

/-- One round from the state `goR`. -/
theorem good_goR {f : Fin n → Bool} {L M : ℤ} {c : Config n} (hB : Base f L M c)
    (hI : Inv f M c .goR) : Good f L M .goR c (stp f .goR c) := by
  obtain ⟨hc, hC, hr, ⟨a, ha⟩, j, hj, hfj⟩ := hI
  by_cases h1 : T c c.robot.1 (c.robot.2 + 1)
  · have e : stp f .goR c = (.goR, mv c c.robot.1 (c.robot.2 + 1)) := by
      simp only [stp, dl, (nbr_up f c).2 h1, ap_up, ↓reduceIte]
    rw [e]
    have y1 := T_y h1
    refine good_mv hB ⟨hc, hC, h1, ⟨a, ha⟩, j, hj, hfj⟩ id id ?_
    simp only [gg, xp, ph, dd, true_and]
    omega
  · obtain ⟨i, hi, hp, hl⟩ := ap_lift hc hr
    have e : stp f .goR c = (.lifted, lf c i) := by
      simp only [stp, dl, mt (nbr_up f c).1 h1, hl, Bool.false_eq_true, ↓reduceIte]
    rw [e]
    have hT := T_lf hB hc hi hp
    have hins : ins c.robot.1 c.robot.2 (T (lf c i)) = T c := by
      funext u v
      apply propext
      unfold ins
      rw [hT]
      constructor
      · rintro (⟨rfl, rfl⟩ | h)
        · exact hr
        · exact h.1
      · intro h
        by_cases h' : u = c.robot.1 ∧ v = c.robot.2
        · exact Or.inl h'
        · exact Or.inr ⟨h, h'⟩
    obtain ⟨_, har, hac⟩ := ha _ _ hr
    refine ⟨⟨Base_lf hB hc hi, i, a, rfl, hp, ?_, ?_, ?_⟩,
      Or.inr (rank_lt False.elim (Or.inr ⟨rfl, ?_⟩)), fun h => h.1.elim⟩
    · intro u v
      show T (lf c i) u v ↔ u = c.robot.1 ∧ a ≤ v ∧ v ≤ c.robot.2 - 1
      rw [hT]
      constructor
      · rintro ⟨h2, h3⟩
        obtain ⟨h4, h5, h6⟩ := ha _ _ h2
        refine ⟨h4, h5, ?_⟩
        by_contra h7
        have : v ≠ c.robot.2 := fun h => h3 ⟨h4, h⟩
        exact h1 (h6 _ (by omega) (by omega))
      · rintro ⟨rfl, h2, h3⟩
        exact ⟨hac v h2 (by omega), fun h => by omega⟩
    · show Conn (ins c.robot.1 c.robot.2 (T (lf c i)))
      rw [hins]; exact hC
    · by_cases hij : i = j
      · exact Or.inl (hij ▸ hfj)
      · exact Or.inr ⟨j, ⟨fun h => hij (Option.some.inj h), hj.2⟩, hfj⟩
    · simp only [gg, xp, ph, true_and]
      omega

/-- With no tile above and none on the left, the neighbours of a node are the one below and the two
on the right. -/
theorem lifted_nbr {c : Config n} {x y u v : ℤ} (hu : ¬ T c x (y + 1)) (hl : ¬ Lf c x y)
    (h : T c u v) (hA : A x y u v) :
    (u = x ∧ v = y - 1) ∨ (u = x + 1 ∧ v = y) ∨ (u = x + 1 ∧ v = y - 1) := by
  rcases hA with ⟨rfl, rfl⟩ | hA | hA | hA | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact absurd h hu
  · exact Or.inr (Or.inl hA)
  · exact Or.inr (Or.inr hA)
  · exact Or.inl hA
  · exact absurd (Or.inr h) hl
  · exact absurd (Or.inl h) hl

/-- One round from the state `carry`. -/
theorem good_carry {f : Fin n → Bool} {L M : ℤ} {c : Config n} (hB : Base f L M c)
    (hI : Inv f M c .carry) : Good f L M .carry c (stp f .carry c) := by
  obtain ⟨i, hc, hx, hC, hr, z, hz, hz1, hz2⟩ := hI
  by_cases h1 : T c (c.robot.1 + 1) (c.robot.2 - 1)
  · have e : stp f .carry c = (.climb, mv c (c.robot.1 + 1) c.robot.2) := by
      simp only [stp, dl, (nbr_rightDown f c).2 h1, ap_upRight, ↓reduceIte]
    rw [e]
    have b1 := T_x hB h1
    refine good_mv hB ⟨i, hc, by simp only [mv]; omega, b1.2, ?_⟩ id False.elim ?_
    · have hC' : Conn (T c) := by
        rcases hr with hr | ⟨hr, hu, hl⟩
        · rwa [ins_mem hr] at hC
        · rw [← ins_mem h1]
          refine conn_swap hC hr fun u v huv hA => ?_
          rcases lifted_nbr hu hl huv hA with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
          · exact Or.inr (A_down _ _)
          · exact Or.inl ⟨rfl, rfl⟩
      exact conn_ins hC' h1 (A_symm (A_down _ _))
    · simp only [gg, xp, ph, true_and]
      omega
  by_cases h2 : T c (c.robot.1 + 1) c.robot.2
  · have e : stp f .carry c = (.climb, mv c (c.robot.1 + 1) (c.robot.2 - 1)) := by
      simp only [stp, dl, mt (nbr_rightDown f c).1 h1, (nbr_upRight f c).2 h2, ap_rightDown,
        Bool.false_eq_true, ↓reduceIte]
    rw [e]
    have b1 := T_x hB h2
    refine good_mv hB ⟨i, hc, by simp only [mv]; omega, b1.2, ?_⟩ id False.elim ?_
    · rcases hr with hr | ⟨hr, hu, hl⟩
      · rw [ins_mem hr] at hC
        exact conn_ins hC h2 (A_down _ _)
      · refine conn_swap hC hr fun u v huv hA => ?_
        rcases lifted_nbr hu hl huv hA with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
        · exact Or.inr (A_down _ _)
        · exact Or.inl ⟨rfl, rfl⟩
    · simp only [gg, xp, ph, true_and]
      omega
  · have e : stp f .carry c = (.carry, mv c c.robot.1 (c.robot.2 - 1)) := by
      simp only [stp, dl, mt (nbr_rightDown f c).1 h1, mt (nbr_upRight f c).1 h2, ap_down,
        Bool.false_eq_true, ↓reduceIte]
    rw [e]
    have hzy : z ≠ c.robot.2 := by
      rintro rfl
      exact hz2.elim h2 h1
    have h3 : T c c.robot.1 (c.robot.2 - 1) := hz1 _ (by omega) (by omega)
    have y1 := T_y h3
    refine good_mv hB ⟨i, hc, hx, ?_, Or.inl h3, z, by simp only [mv]; omega, ?_, hz2⟩ id id ?_
    · show Conn (ins c.robot.1 (c.robot.2 - 1) (T c))
      rcases hr with hr | ⟨hr, hu, hl⟩
      · rw [ins_mem hr] at hC
        rw [ins_mem h3]
        exact hC
      · refine conn_swap hC hr fun u v huv hA => ?_
        rcases lifted_nbr hu hl huv hA with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl h
        · exact absurd huv h2
        · exact absurd huv h1
    · intro w h4 h5
      exact hz1 w h4 (by simp only [mv] at h5; omega)
    · simp only [gg, xp, ph, dd, true_and]
      omega

/-- One round from the state `climb`. -/
theorem good_climb {f : Fin n → Bool} {L M : ℤ} {c : Config n} (hB : Base f L M c)
    (hI : Inv f M c .climb) : Good f L M .climb c (stp f .climb c) := by
  obtain ⟨i, hc, hx, hM, hC⟩ := hI
  have hh : (vw f c).here.isSome = true ↔ T c c.robot.1 c.robot.2 := by
    rw [← tileAt_isSome]
    simp [vw]
  by_cases h1 : T c c.robot.1 c.robot.2
  · have e : stp f .climb c = (.climb, mv c c.robot.1 (c.robot.2 + 1)) := by
      simp only [stp, dl, hh.2 h1, ap_up, ↓reduceIte]
    rw [e]
    have y1 := T_y h1
    rw [ins_mem h1] at hC
    refine good_mv hB ⟨i, hc, hx, hM, conn_ins hC h1 (A_up _ _)⟩ id id ?_
    simp only [gg, xp, ph, dd, true_and]
    omega
  · have e : stp f .climb c = (.up, pl c i) := by
      simp only [stp, dl, mt hh.1 h1, ap_place hc h1, Bool.false_eq_true, ↓reduceIte]
    rw [e]
    have b := hB.box i
    have hT := T_pl hB hc
    refine ⟨⟨Base_pl hB hc h1 ⟨by omega, hM⟩, rfl, by rw [hT]; exact hC, by
        rw [hT]; exact Or.inl ⟨rfl, rfl⟩⟩,
      Or.inr (rank_lt False.elim (Or.inl (Phi_pl_shift hB hx hM))), fun h => h.1.elim⟩

/-- One round from the state `lifted`. -/
theorem good_lifted {f : Fin n → Bool} {L M : ℤ} {c : Config n} (hB : Base f L M c)
    (hI : Inv f M c .lifted) : Good f L M .lifted c (stp f .lifted c) := by
  obtain ⟨i, a, hc, hp, hS, hC, hf⟩ := hI
  have hr : ¬ T c c.robot.1 c.robot.2 := fun h => by
    have := (hS _ _).1 h
    omega
  have hh : (vw f c).carrying = some true ↔ f i = true := by simp [vw, hc]
  by_cases h1 : f i = true
  · have e : stp f .lifted c = (.post, dc c i) := by
      simp only [stp, dl, hh.2 h1, ap_discard hc hr, ↓reduceIte]
    rw [e]
    have hT := T_dc hc
    refine ⟨⟨Base_dc hB hc h1, rfl, ⟨a, ?_⟩, ?_⟩,
      Or.inr (rank_lt False.elim (Or.inl (Phi_dc hB hc))), fun h => h.1.elim⟩
    · unfold Seg; rw [hT]; exact hS
    · rw [hT]; exact hC
  · have e : stp f .lifted c = (.sink, mv c c.robot.1 (c.robot.2 - 1)) := by
      simp only [stp, dl, mt hh.1 h1, ap_down, ↓reduceIte]
    rw [e]
    obtain ⟨j, hj, hfj⟩ := hf.resolve_left h1
    have hj' := (hS _ _).1 ⟨j, hj, rfl⟩
    have h3 : T c c.robot.1 (c.robot.2 - 1) := (hS _ _).2 ⟨rfl, by omega, le_rfl⟩
    refine good_mv hB ⟨i, a, c.robot.2 - 1, hc, ?_, hS, by simp only [mv]; omega, le_rfl, ?_,
      j, hj, hfj⟩ id ?_ ?_
    · show c.pos i = (c.robot.1, c.robot.2 - 1 + 1)
      rw [hp]
      exact Prod.ext rfl (by simp only; omega)
    · show Conn (T c)
      rw [← ins_mem h3]
      refine conn_swap hC hr fun u v huv hA => ?_
      have := (hS _ _).1 huv
      unfold A at hA ⊢
      omega
    · rintro ⟨k, hk, hfk⟩
      have : i = k := Option.some.inj (hc.symm.trans hk)
      exact absurd (this ▸ hfk) h1
    · simp only [gg, xp, ph, true_and]
      omega

/-- One round from the state `sink`. -/
theorem good_sink {f : Fin n → Bool} {L M : ℤ} {c : Config n} (hB : Base f L M c)
    (hI : Inv f M c .sink) : Good f L M .sink c (stp f .sink c) := by
  obtain ⟨i, a, b, hc, hp, hS, ha, hb, hC, hF⟩ := hI
  have hr : T c c.robot.1 c.robot.2 := (hS _ _).2 ⟨rfl, ha, hb⟩
  have y0 := T_y hr
  by_cases h1 : T c c.robot.1 (c.robot.2 - 1)
  · have e : stp f .sink c = (.sink, mv c c.robot.1 (c.robot.2 - 1)) := by
      simp only [stp, dl, (nbr_down f c).2 h1, ap_down, ↓reduceIte]
    rw [e]
    have := (hS _ _).1 h1
    refine good_mv hB ⟨i, a, b, hc, hp, hS, this.2.1, this.2.2, hC, hF⟩ id id ?_
    simp only [gg, xp, ph, dd, true_and]
    omega
  · have e : stp f .sink c = (.drop, mv c c.robot.1 (c.robot.2 - 1)) := by
      simp only [stp, dl, mt (nbr_down f c).1 h1, ap_down, Bool.false_eq_true, ↓reduceIte]
    rw [e]
    have hya : c.robot.2 = a := by
      by_contra h
      exact h1 ((hS _ _).2 ⟨rfl, by omega, by omega⟩)
    refine good_mv hB ⟨i, a, b, hc, hp, hS, by simp only [mv]; omega, by omega,
      conn_ins hC hr (A_down _ _), hF⟩ id id ?_
    simp only [gg, xp, ph, true_and]
    omega

/-- One round from the state `drop`. -/
theorem good_drop {f : Fin n → Bool} {L M : ℤ} {c : Config n} (hB : Base f L M c)
    (hI : Inv f M c .drop) : Good f L M .drop c (stp f .drop c) := by
  obtain ⟨i, a, b, hc, hp, hS, hy, hab, hC, hF⟩ := hI
  have hr : ¬ T c c.robot.1 c.robot.2 := fun h => by
    have := (hS _ _).1 h
    omega
  have e : stp f .drop c = (.up, pl c i) := by
    simp only [stp, dl, ap_place hc hr]
  rw [e]
  have b := hB.box i
  rw [hp] at b
  have hT := T_pl hB hc
  refine ⟨⟨Base_pl hB hc hr b, rfl, by rw [hT]; exact hC, by
      rw [hT]; exact Or.inl ⟨rfl, rfl⟩⟩, Or.inr ?_, fun h => h.1.elim⟩
  by_cases h : f i = true
  · exact rank_lt_stale id ⟨i, hc, h⟩
  · exact rank_lt False.elim (Or.inl (Phi_pl_rotate hB hc hp hS hy (by simpa using h) hF))

/-- One round from the state `post`. -/
theorem good_post {f : Fin n → Bool} {L M : ℤ} {c : Config n} (hB : Base f L M c)
    (hI : Inv f M c .post) : Good f L M .post c (stp f .post c) := by
  obtain ⟨hc, ⟨a, hS⟩, hC⟩ := hI
  have hr : ¬ T c c.robot.1 c.robot.2 := fun h => by
    have := (hS _ _).1 h
    omega
  by_cases h1 : T c c.robot.1 (c.robot.2 - 1)
  · have e : stp f .post c = (.up, mv c c.robot.1 (c.robot.2 - 1)) := by
      simp only [stp, dl, (nbr_down f c).2 h1, ap_down, ↓reduceIte]
    rw [e]
    refine good_mv hB ⟨hc, ?_, h1⟩ id id ?_
    · show Conn (T c)
      rw [← ins_mem h1]
      refine conn_swap hC hr fun u v huv hA => ?_
      have := (hS _ _).1 huv
      unfold A at hA ⊢
      omega
    · simp only [gg]
      omega
  · have e : stp f .post c = (.post, c) := by
      simp only [stp, dl, mt (nbr_down f c).1 h1, Bool.false_eq_true, ↓reduceIte]
      rfl
    rw [e]
    have hn : ∀ u v, ¬ T c u v := fun u v h => by
      have := (hS _ _).1 h
      exact h1 ((hS _ _).2 ⟨rfl, by omega, le_rfl⟩)
    refine ⟨⟨hB, hc, ⟨a, hS⟩, hC⟩, Or.inl ⟨trivial, fun i _ => ?_, 0, fun u v h =>
      absurd h (hn u v)⟩, id⟩
    by_contra hg
    exact hn _ _ ⟨i, ⟨by simp [hc], by simpa using hg⟩, rfl⟩

/-- **One round** keeps the invariant, lowers the rank unless the configuration is final, and keeps
a final configuration final. -/
theorem step_all {f : Fin n → Bool} {L M : ℤ} {c : Config n} (q : St) (hB : Base f L M c)
    (hI : Inv f M c q) : Good f L M q c (stp f q c) := by
  cases q with
  | up => exact good_up hB hI
  | down R F => exact good_down hB hI
  | goS => exact good_goS hB hI
  | goR => exact good_goR hB hI
  | carry => exact good_carry hB hI
  | climb => exact good_climb hB hI
  | lifted => exact good_lifted hB hI
  | sink => exact good_sink hB hI
  | drop => exact good_drop hB hI
  | post => exact good_post hB hI

/-! ## The run -/

/-- New faults keep a posed faulty tile faulty. -/
theorem Fp_mono {f g : Fin n → Bool} (h : ∀ i, f i = true → g i = true) {c : Config n}
    (hF : Fp f c) : Fp g c := by
  obtain ⟨j, hj, hf⟩ := hF
  exact ⟨j, hj, h j hf⟩

/-- New faults keep the invariant. -/
theorem Inv_mono {f g : Fin n → Bool} (h : ∀ i, f i = true → g i = true) {M : ℤ} {c : Config n}
    {q : St} (hI : Inv f M c q) : Inv g M c q := by
  cases q with
  | up => exact hI
  | down R F =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hI
    exact ⟨h1, h2, h3, h4, h5, h6, fun hh => Fp_mono h (h7 hh)⟩
  | goS => exact hI
  | goR =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := hI
    exact ⟨h1, h2, h3, h4, Fp_mono h h5⟩
  | carry => exact hI
  | climb => exact hI
  | lifted =>
    obtain ⟨i, a, h1, h2, h3, h4, h5⟩ := hI
    exact ⟨i, a, h1, h2, h3, h4, h5.imp (h i) (Fp_mono h)⟩
  | sink =>
    obtain ⟨i, a, b, h1, h2, h3, h4, h5, h6, h7⟩ := hI
    exact ⟨i, a, b, h1, h2, h3, h4, h5, h6, Fp_mono h h7⟩
  | drop =>
    obtain ⟨i, a, b, h1, h2, h3, h4, h5, h6, h7⟩ := hI
    exact ⟨i, a, b, h1, h2, h3, h4, h5, h6, Fp_mono h h7⟩
  | post => exact hI

/-- The invariant gives Connectivity: the posed tiles with the robot's node are connected. -/
theorem Inv_conn {f : Fin n → Bool} {M : ℤ} {c : Config n} {q : St} (hI : Inv f M c q) :
    Conn (ins c.robot.1 c.robot.2 (T c)) := by
  cases q with
  | up => rw [ins_mem hI.2.2]; exact hI.2.1
  | down R F => rw [ins_mem hI.2.2.1]; exact hI.2.1
  | goS => rw [ins_mem hI.2.2.1]; exact hI.2.1
  | goR => rw [ins_mem hI.2.2.1]; exact hI.2.1
  | carry => obtain ⟨_, _, _, h, _⟩ := hI; exact h
  | climb => obtain ⟨_, _, _, _, h⟩ := hI; exact h
  | lifted => obtain ⟨_, _, _, _, _, h, _⟩ := hI; exact h
  | sink =>
    obtain ⟨_, _, _, _, _, hS, h1, h2, h, _⟩ := hI
    rw [ins_mem ((hS _ _).2 ⟨rfl, h1, h2⟩)]
    exact h
  | drop => obtain ⟨_, _, _, _, _, _, _, _, h, _⟩ := hI; exact h
  | post => exact hI.2.2

/-- The coordinate form of connectivity gives Connectivity of the model. -/
theorem connected_of_conn {c : Config n} (h : Conn (ins c.robot.1 c.robot.2 (T c))) :
    Connected c := by
  have e : ∀ u : Node, c.occupied u ↔ ins c.robot.1 c.robot.2 (T c) u.1 u.2 := by
    intro u
    unfold Config.occupied ins T
    rw [Prod.ext_iff]
  intro u v hu hv
  refine Relation.ReflTransGen.mono ?_ _ _ (h u v ((e u).1 hu) ((e v).1 hv))
  rintro a b ⟨h1, h2, h3⟩
  exact ⟨(e a).2 h1, (e b).2 h2, (grid_iff a b).2 h3⟩

/-- Faults are permanent. -/
theorem faulty_mono (w : World) {s t : ℕ} (h : s ≤ t) (i : Fin w.n)
    (hf : w.faultyAt s i = true) : w.faultyAt t i = true := by
  unfold World.faultyAt at *
  cases hi : w.failAt i with
  | none => simp [hi] at hf
  | some r =>
    simp only [hi, decide_eq_true_eq] at hf ⊢
    omega

/-- After some round no tile fails any more. -/
theorem faulty_const (w : World) : ∃ T₀, ∀ t, T₀ ≤ t → w.faultyAt t = w.faultyAt T₀ := by
  refine ⟨∑ i, (w.failAt i).getD 0, fun t ht => ?_⟩
  funext i
  have h1 : (w.failAt i).getD 0 ≤ ∑ i, (w.failAt i).getD 0 :=
    Finset.single_le_sum (f := fun i => (w.failAt i).getD 0) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
  unfold World.faultyAt
  cases hi : w.failAt i with
  | none => rfl
  | some r =>
    rw [hi] at h1
    simp only [Option.getD_some] at h1
    have h2 : r ≤ t := h1.trans ht
    simp [h1, h2]

/-- A bound on the columns of the initial tiles. -/
def W0 (w : World) : ℕ := ∑ i, (w.init i).1.natAbs

/-- The invariant holds at the start of an admitted world. -/
theorem inv_init (w : World) (h1 : Function.Injective w.init) (h2 : (tileGraph w.init).IsTree) :
    Base (w.faultyAt 0) (-(W0 w : ℤ)) (W0 w) (init w) ∧
      Inv (w.faultyAt 0) (W0 w) (init w) .up := by
  have hp : ∀ i, (init w).posed i := fun i => ⟨by simp [init], rfl⟩
  refine ⟨⟨fun i j _ _ h => h1 h, fun i => ?_, fun i h => ?_, fun i h => ?_⟩, rfl, ?_,
    w.start, hp _, rfl⟩
  · have : (w.init i).1.natAbs ≤ W0 w :=
      Finset.single_le_sum (f := fun i => (w.init i).1.natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    show -(W0 w : ℤ) ≤ (w.init i).1 ∧ (w.init i).1 ≤ W0 w
    omega
  · simp [init] at h
  · simp [init] at h
  · rintro a b ⟨i, _, hi⟩ ⟨j, _, hj⟩
    obtain rfl : w.init i = a := hi
    obtain rfl : w.init j = b := hj
    have hr := h2.1.preconnected i j
    rw [SimpleGraph.reachable_iff_reflTransGen] at hr
    exact Relation.ReflTransGen.lift w.init
      (fun a b h => ⟨⟨a, hp a, rfl⟩, ⟨b, hp b, rfl⟩, (grid_iff _ _).1 h⟩) _ _ hr

/-- **The invariant holds at every round**, whatever the fault schedule. -/
theorem inv_run (w : World) (h1 : Function.Injective w.init) (h2 : (tileGraph w.init).IsTree)
    (t : ℕ) : Base (w.faultyAt t) (-(W0 w : ℤ)) (W0 w) (srun w t).2 ∧
      Inv (w.faultyAt t) (W0 w) (srun w t).2 (srun w t).1 := by
  induction t with
  | zero => exact inv_init w h1 h2
  | succ t ih =>
    obtain ⟨hB, hI⟩ := (step_all _ ih.1 ih.2).1
    have hm := faulty_mono w (Nat.le_succ t)
    exact ⟨⟨hB.inj, hB.box, fun i h => hm i (hB.gone i h), hB.cg⟩, Inv_mono hm hI⟩

/-- **After the last fault** a final configuration is reached. -/
theorem eventually_clean (w : World) (h1 : Function.Injective w.init)
    (h2 : (tileGraph w.init).IsTree) {T₀ : ℕ}
    (hT : ∀ t, T₀ ≤ t → w.faultyAt t = w.faultyAt T₀) :
    ∃ t, T₀ ≤ t ∧ Clean (w.faultyAt T₀) (srun w t).1 (srun w t).2 := by
  have key : ∀ r : ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ, ∀ t, T₀ ≤ t →
      rank (w.faultyAt T₀) (-(W0 w : ℤ)) (W0 w) (srun w t).1 (srun w t).2 = r →
      ∃ t, T₀ ≤ t ∧ Clean (w.faultyAt T₀) (srun w t).1 (srun w t).2 := by
    intro r
    induction r using WellFoundedLT.induction with
    | ind r ih =>
      intro t ht hr
      obtain ⟨hB, hI⟩ := inv_run w h1 h2 t
      have hs := (step_all _ hB hI).2.1
      rw [hT t ht] at hs
      rcases hs with hs | hs
      · exact ⟨t, ht, hs⟩
      · refine ih _ (hr ▸ hs) (t + 1) (by omega) ?_
        simp only [srun, hT t ht]
  exact key _ T₀ le_rfl rfl

/-- A final configuration stays final. -/
theorem clean_stays (w : World) (h1 : Function.Injective w.init)
    (h2 : (tileGraph w.init).IsTree) {T₀ s : ℕ}
    (hT : ∀ t, T₀ ≤ t → w.faultyAt t = w.faultyAt T₀) (hs : T₀ ≤ s)
    (hc : Clean (w.faultyAt T₀) (srun w s).1 (srun w s).2) (t : ℕ) (ht : s ≤ t) :
    Clean (w.faultyAt T₀) (srun w t).1 (srun w t).2 := by
  induction t, ht using Nat.le_induction with
  | base => exact hc
  | succ t ht ih =>
    obtain ⟨hB, hI⟩ := inv_run w h1 h2 t
    have := (step_all _ hB hI).2.2
    rw [hT t (hs.trans ht)] at this
    simpa only [srun, hT t (hs.trans ht)] using this ih

/-- In a state of the walk the robot carries nothing. -/
theorem carry_none {f : Fin n → Bool} {M : ℤ} {c : Config n} {q : St} (hI : Inv f M c q)
    (hw : isW q) : c.carry = none := by
  cases q with
  | up => exact hI.1
  | down R F => exact hI.1
  | post => exact hI.1
  | goS => exact hw.elim
  | goR => exact hw.elim
  | carry => exact hw.elim
  | climb => exact hw.elim
  | lifted => exact hw.elim
  | sink => exact hw.elim
  | drop => exact hw.elim

/-- **`columnAlgo` solves Dynamic Tree Maintenance** on every admitted world: any initial tree, any
start tile, any fault schedule. -/
theorem columnAlgo_solves (w : World) (h1 : Function.Injective w.init)
    (h2 : (tileGraph w.init).IsTree) : Solves columnAlgo w := by
  have hrun : ∀ t, (run columnAlgo w t).2 = (srun w t).2 := fun t => by rw [run_eq]
  refine ⟨fun t => ?_, fun t i h => ?_, ?_⟩
  · rw [hrun]
    exact connected_of_conn (Inv_conn (inv_run w h1 h2 t).2)
  · rw [hrun] at h
    exact (inv_run w h1 h2 t).1.gone i h
  · obtain ⟨T₀, hT⟩ := faulty_const w
    obtain ⟨s, hs, hc⟩ := eventually_clean w h1 h2 hT
    refine ⟨s, fun t ht => ?_⟩
    obtain ⟨hw, hg, x, hx⟩ := clean_stays w h1 h2 hT hs hc t ht
    obtain ⟨hB, hI⟩ := inv_run w h1 h2 t
    have hn := carry_none hI hw
    have hft := hT t (hs.trans ht)
    rw [hrun]
    refine ⟨fun i hi => hg i (hft ▸ hi), fun i hi => ⟨by simp [hn], ?_⟩, ?_⟩
    · by_contra h
      have := hB.gone i (by simpa using h)
      rw [hi] at this
      exact absurd this (by decide)
    · refine acyclic_column _ ?_ x fun i => hx _ _ ⟨i.1, i.2.1, rfl⟩
      intro i j hij
      exact Subtype.ext (hB.inj _ _ i.2.1 j.2.1 hij)

/-! ## The survey row -/

/-- **Survey result [Wang2026Tree]** (Theorem 2, p.7) on the variant "Tree, one agent", over
`model_tree`: one robot with a finite automaton solves Dynamic Tree Maintenance on every admitted
world. The witness is `columnAlgo`, not the paper's algorithm DTM. -/
theorem obligation_Wang2026Tree_tree_0_at_model :
    Claims.hybrid_maintenance.obligation_Wang2026Tree_tree_0 model_tree
      model_tree_assumptions :=
  ⟨columnAlgo, trivial, trivial, trivial, trivial, ⟨w0, one_tile_tree _⟩,
    fun w hw => columnAlgo_solves w hw.1 hw.2⟩

/-- The row's algorithm also meets the goal on a world with a fault: the one tile of `w1`, faulty
from round `0`, is discarded. The idle robot fails there (`Tree.idle_fails_w1`). -/
theorem columnAlgo_solves_w1 : model_tree.Solves columnAlgo w1 :=
  columnAlgo_solves w1 (one_tile_tree _).1 (one_tile_tree _).2

end MobilityMatters.Survey.HybridMaintenance.RowsTree
