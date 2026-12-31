module

public import MobilityMatters.Survey.ShapeFormationAmoebots.Rows.SilbotLine.WRainDefs
public import MobilityMatters.Survey.ShapeFormationAmoebots.Shared.DupCnPointed
public import MobilityMatters.Survey.ShapeFormationAmoebots.Shared.CnPushRunCommon

@[expose] public section

/-!
# WRain keeps its support connected under the extended adjacency `Rel21`

Hub task #951 (shape-formation-amoebots / silbot-line), split piece 2 (hub task #1981).  This
replaces the informal Claim 4 (Connectivity) of [Navarra2023Line] (PDF pp. 8-9): the support of the
configuration (occupied and semi-occupied nodes, `Silbot.support`) may lose plain connectivity
during a run (Figure 3g), but it stays connected when the offset `±(E + SE)` of the common frame
(position 15 of Figure 2c) also counts as an edge.

Proof.  Write a node in the basis (East, South-East) of the frame: its *column* `cn_u` is its
coefficient on East, its *row* `cn_v` minus its coefficient on South-East.  The six lattice
directions and `±(E + SE)` are then the eight king moves (`cn_K`, `cn_adjK`, `cn_K_rel`).

A *faller top* (`cn_top`) is the head of a particle expanded toward South-East, or contracted and
holding a decision to expand there; a *headless tail* is a semi-occupied node.  A king edge
`{a, b}` of the support is **unreliable** (`cn_Bad`) when
* `a` is a faller top and `b` lies in the row above `a` (the view of `a` is stale there), or
* `a` is a headless tail and `b = a + E + SE`, or
* `a` is a headless tail, `b = a + E` and `b` is a faller top.

The invariant (`cn_RC`, `cn_run`): **the support is connected through reliable king edges**; it
gives `Conn21`.  It is inductive (`cn_step`):
* start: no faller top, no headless tail, and lattice edges are king edges (`cn_base`);
* a look deciding South-East at `h` (`cn_look_se`, `cn_RC_look`): the particle is neither `Near` nor
  `Upper`, so `h + NW` and `h + NE` are outside the support, `h + NW + W` holds no head (as a
  headless tail its edge to `h` is unreliable already) and `h + W` is no headless tail: no reliable
  edge is lost;
* the other looks, and the moves that change no shape, only remove faller tops (`cn_pend`);
* an expansion adds at most its target, joined to its head by a reliable edge (`cn_expand`,
  `cn_RC_grow`);
* a contraction toward East leaves its node `h` as a headless tail: the pusher (`cn_Push`: WRain
  expands East only when `Pointed`) cannot contract into the occupied node.  A contraction toward
  South-East either leaves `h` as a headless tail or frees it.  If `h` stays, the edges lost at `h`
  have detours through the new head (`cn_RC_slide`).  If `h` is freed, `h` was a faller top, so
  none of its reliable neighbours is in the row above, and each is a reliable neighbour of the new
  head `h + SE` (`cn_RC_drop`).

Evidence (worker-9, 29 Nov 2026, simulation of the engine's exact semantics): exhaustive over all
event interleavings from every connected contracted start with `n ≤ 5` (1.41 M states; plain
connectivity fails in 76 676 of them, `Conn21` in none) and 89 k random moves with `n ≤ 25`.  The
invariant above with `cn_Push` (worker-10, 2 Dec 2026, before the proof): it holds on every
reachable state with `n ≤ 7` (207 076 states); and of the 166 031 250 configurations of 5 particles
in a 5 × 5 box, reachable or not, 237 649 satisfy both and no step leaves them (likewise for 2, 3
and 4 particles).

| statement | status |
|---|---|
| `conn21_invariant` | PROVED |
-/

namespace MobilityMatters.Survey.ShapeFormationAmoebots.SilbotLineWRain

open MobilityMatters MobilityMatters.Matter MobilityMatters.Assemble.Matter
open scoped Classical
noncomputable section

/-! ## Frame coordinates -/

/-- The **column** of a node: its coefficient on the frame's East in the basis
(East, South-East). -/
def cn_u (o : LocalOrientation) (x : Node) : ℤ :=
  ((eDir o).1 * (seDir o).2 - (eDir o).2 * (seDir o).1) *
    (x.1 * (seDir o).2 - x.2 * (seDir o).1)

/-- The **row** of a node: minus its coefficient on the frame's South-East. -/
def cn_v (o : LocalOrientation) (x : Node) : ℤ :=
  ((eDir o).1 * (seDir o).2 - (eDir o).2 * (seDir o).1) *
    ((eDir o).2 * x.1 - (eDir o).1 * x.2)

/-- The column `cn_u` is additive: the column of a sum of two nodes is the sum of
their columns, for the same orientation `o`. -/
private theorem cn_u_add (o : LocalOrientation) (x y : Node) :
    cn_u o (x + y) = cn_u o x + cn_u o y := by
  unfold cn_u; simp only [Prod.fst_add, Prod.snd_add]; ring

/-- The row `cn_v` is additive: the row of a sum of two nodes is the sum of
their rows, for the same orientation `o`. -/
private theorem cn_v_add (o : LocalOrientation) (x y : Node) :
    cn_v o (x + y) = cn_v o x + cn_v o y := by
  unfold cn_v; simp only [Prod.fst_add, Prod.snd_add]; ring

/-- The frame facts, checked on the twelve orientations. -/
private theorem cn_frame (o : LocalOrientation) :
    cn_u o (eDir o) = 1 ∧ cn_v o (eDir o) = 0 ∧ cn_u o (seDir o) = 0 ∧
      cn_v o (seDir o) = -1 ∧ eDir o ≠ seDir o ∧
      ((eDir o).1 * (seDir o).2 - (eDir o).2 * (seDir o).1) *
        ((eDir o).1 * (seDir o).2 - (eDir o).2 * (seDir o).1) = 1 := by
  obtain ⟨r, b⟩ := o
  revert r b
  decide

/-- The columns and rows of the frame's North-East, North-West, West and South-West. -/
private theorem cn_dirs (o : LocalOrientation) :
    cn_u o (dirVec (o.toGlobal 1)) = 1 ∧ cn_v o (dirVec (o.toGlobal 1)) = 1 ∧
      cn_u o (dirVec (o.toGlobal 2)) = 0 ∧ cn_v o (dirVec (o.toGlobal 2)) = 1 ∧
      cn_u o (dirVec (o.toGlobal 3)) = -1 ∧ cn_v o (dirVec (o.toGlobal 3)) = 0 ∧
      cn_u o (dirVec (o.toGlobal 4)) = -1 ∧ cn_v o (dirVec (o.toGlobal 4)) = -1 := by
  obtain ⟨r, b⟩ := o
  revert r b
  decide

/-- A lattice step changes the column and the row by at most one. -/
private theorem cn_dirK (o : LocalOrientation) (d : ZMod 6) :
    cn_u o (dirVec d) ≤ 1 ∧ -1 ≤ cn_u o (dirVec d) ∧
      cn_v o (dirVec d) ≤ 1 ∧ -1 ≤ cn_v o (dirVec d) := by
  obtain ⟨r, b⟩ := o
  revert r b d
  decide

/-- Every global direction `d : ZMod 6` is the image under `o.toGlobal` of some
local direction `d'` for the orientation `o`; i.e. `o.toGlobal` is surjective. -/
private theorem cn_surj (o : LocalOrientation) (d : ZMod 6) : ∃ d', o.toGlobal d' = d := by
  obtain ⟨r, b⟩ := o
  revert r b d
  decide

/-- A node is recovered from its column and its row (first component). -/
private theorem cn_fst (o : LocalOrientation) (x : Node) :
    x.1 = cn_u o x * (eDir o).1 - cn_v o x * (seDir o).1 := by
  obtain ⟨-, -, -, -, -, hd⟩ := cn_frame o
  unfold cn_u cn_v
  linear_combination (-x.1) * hd

/-- A node is recovered from its column and its row (second component). -/
private theorem cn_snd (o : LocalOrientation) (x : Node) :
    x.2 = cn_u o x * (eDir o).2 - cn_v o x * (seDir o).2 := by
  obtain ⟨-, -, -, -, -, hd⟩ := cn_frame o
  unfold cn_u cn_v
  linear_combination (-x.2) * hd

/-- Column and row determine the node. -/
private theorem cn_inj (o : LocalOrientation) (x y : Node) (hu : cn_u o x = cn_u o y)
    (hv : cn_v o x = cn_v o y) : x = y := by
  have h1 : x.1 = y.1 := by
    have e := cn_fst o x
    rw [hu, hv] at e
    exact e.trans (cn_fst o y).symm
  have h2 : x.2 = y.2 := by
    have e := cn_snd o x
    rw [hu, hv] at e
    exact e.trans (cn_snd o y).symm
  exact Prod.ext h1 h2

/-- The column and row of the East and South-East neighbours. -/
private theorem cn_coord (o : LocalOrientation) (h w : Node) :
    (w = h + eDir o → cn_u o w = cn_u o h + 1 ∧ cn_v o w = cn_v o h) ∧
      (w = h + seDir o → cn_u o w = cn_u o h ∧ cn_v o w = cn_v o h - 1) := by
  obtain ⟨ue, ve, us, vs, -, -⟩ := cn_frame o
  constructor
  · intro hw
    have h1 := cn_u_add o h (eDir o)
    have h2 := cn_v_add o h (eDir o)
    rw [← hw] at h1 h2
    constructor
    · omega
    · omega
  · intro hw
    have h1 := cn_u_add o h (seDir o)
    have h2 := cn_v_add o h (seDir o)
    rw [← hw] at h1 h2
    constructor
    · omega
    · omega

/-- Adjacency in `lattice` is exactly a unit step: `y` is adjacent to `x` iff
`y = x + dirVec d` for some direction `d : ZMod 6`. -/
private theorem cn_adj_iff (x y : Node) : lattice.Adj x y ↔ ∃ d : ZMod 6, y = x + dirVec d :=
  Iff.rfl

/-- The **king relation** in frame coordinates: at most one column and one row apart. -/
def cn_K (o : LocalOrientation) (a b : Node) : Prop :=
  cn_u o b ≤ cn_u o a + 1 ∧ cn_u o a ≤ cn_u o b + 1 ∧
    cn_v o b ≤ cn_v o a + 1 ∧ cn_v o a ≤ cn_v o b + 1

/-- Lattice neighbours are king neighbours. -/
private theorem cn_adjK (o : LocalOrientation) {a b : Node} (h : lattice.Adj a b) :
    cn_K o a b := by
  obtain ⟨d, hd⟩ := (cn_adj_iff a b).1 h
  obtain ⟨d1, d2, d3, d4⟩ := cn_dirK o d
  have hu := cn_u_add o a (dirVec d)
  have hv := cn_v_add o a (dirVec d)
  rw [← hd] at hu hv
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- Distinct king neighbours are `Rel21` neighbours. -/
private theorem cn_K_rel (o : LocalOrientation) {a b : Node} (hK : cn_K o a b) (hab : a ≠ b) :
    Rel21 o a b := by
  obtain ⟨ue, ve, us, vs, -, -⟩ := cn_frame o
  obtain ⟨u1, v1, u2, v2, u3, v3, u4, v4⟩ := cn_dirs o
  obtain ⟨k1, k2, k3, k4⟩ := hK
  have hu : cn_u o b = cn_u o a - 1 ∨ cn_u o b = cn_u o a ∨ cn_u o b = cn_u o a + 1 := by omega
  have hv : cn_v o b = cn_v o a - 1 ∨ cn_v o b = cn_v o a ∨ cn_v o b = cn_v o a + 1 := by omega
  rcases hu with hu | hu | hu
  · rcases hv with hv | hv | hv
    · have hb : b = a + dirVec (o.toGlobal 4) :=
        cn_inj o _ _ (by rw [cn_u_add, u4]; omega) (by rw [cn_v_add, v4]; omega)
      exact Or.inl ((cn_adj_iff a b).2 ⟨o.toGlobal 4, hb⟩)
    · have hb : b = a + dirVec (o.toGlobal 3) :=
        cn_inj o _ _ (by rw [cn_u_add, u3]; omega) (by rw [cn_v_add, v3]; omega)
      exact Or.inl ((cn_adj_iff a b).2 ⟨o.toGlobal 3, hb⟩)
    · have hb : a = b + eDir o + seDir o :=
        cn_inj o _ _ (by rw [cn_u_add, cn_u_add, ue, us]; omega)
          (by rw [cn_v_add, cn_v_add, ve, vs]; omega)
      exact Or.inr (Or.inr hb)
  · rcases hv with hv | hv | hv
    · have hb : b = a + seDir o :=
        cn_inj o _ _ (by rw [cn_u_add, us]; omega) (by rw [cn_v_add, vs]; omega)
      exact Or.inl ((cn_adj_iff a b).2 ⟨o.toGlobal 5, hb⟩)
    · exact absurd (cn_inj o a b (by omega) (by omega)) hab
    · have hb : b = a + dirVec (o.toGlobal 2) :=
        cn_inj o _ _ (by rw [cn_u_add, u2]; omega) (by rw [cn_v_add, v2]; omega)
      exact Or.inl ((cn_adj_iff a b).2 ⟨o.toGlobal 2, hb⟩)
  · rcases hv with hv | hv | hv
    · have hb : b = a + eDir o + seDir o :=
        cn_inj o _ _ (by rw [cn_u_add, cn_u_add, ue, us]; omega)
          (by rw [cn_v_add, cn_v_add, ve, vs]; omega)
      exact Or.inr (Or.inl hb)
    · have hb : b = a + eDir o :=
        cn_inj o _ _ (by rw [cn_u_add, ue]; omega) (by rw [cn_v_add, ve]; omega)
      exact Or.inl ((cn_adj_iff a b).2 ⟨o.toGlobal 0, hb⟩)
    · have hb : b = a + dirVec (o.toGlobal 1) :=
        cn_inj o _ _ (by rw [cn_u_add, u1]; omega) (by rw [cn_v_add, v1]; omega)
      exact Or.inl ((cn_adj_iff a b).2 ⟨o.toGlobal 1, hb⟩)

/-! ## Reliable edges -/

/-- The data the invariant reads from a state: the support, the faller tops and the headless
tails. -/
structure cn_Cfg where
  S : Set Node
  T : Set Node
  H : Set Node

/-- The king edge from `a` to `b` is **unreliable**: `a` is a faller top and `b` is one row
higher; or `a` is a headless tail and `b = a + E + SE`; or `a` is a headless tail, `b = a + E`
and `b` is a faller top. -/
def cn_Bad (o : LocalOrientation) (C : cn_Cfg) (a b : Node) : Prop :=
  (a ∈ C.T ∧ cn_v o b = cn_v o a + 1) ∨
    (a ∈ C.H ∧ cn_u o b = cn_u o a + 1 ∧ cn_v o b = cn_v o a - 1) ∨
    (a ∈ C.H ∧ cn_u o b = cn_u o a + 1 ∧ cn_v o b = cn_v o a ∧ b ∈ C.T)

/-- A **reliable edge**: a king edge of the support, unreliable in neither direction. -/
def cn_E (o : LocalOrientation) (C : cn_Cfg) (a b : Node) : Prop :=
  a ∈ C.S ∧ b ∈ C.S ∧ cn_K o a b ∧ ¬ cn_Bad o C a b ∧ ¬ cn_Bad o C b a

/-- **The invariant**: the support is connected through reliable edges. -/
def cn_RC (o : LocalOrientation) (C : cn_Cfg) : Prop :=
  ∀ x ∈ C.S, ∀ y ∈ C.S, Relation.ReflTransGen (cn_E o C) x y

/-- A reliable edge `cn_E o C a b` is symmetric: `cn_E o C b a` holds, since the
king bounds and the two `cn_Bad` conditions are exchanged when `a` and `b` are. -/
private theorem cn_E_symm {o : LocalOrientation} {C : cn_Cfg} {a b : Node} (h : cn_E o C a b) :
    cn_E o C b a := by
  obtain ⟨haS, hbS, ⟨k1, k2, k3, k4⟩, hB1, hB2⟩ := h
  exact ⟨hbS, haS, ⟨k2, k1, k4, k3⟩, hB2, hB1⟩

/-- Unreliable edges only disappear when the faller tops and the headless tails shrink. -/
private theorem cn_Bad_mono {o : LocalOrientation} {C C' : cn_Cfg}
    (hT : ∀ x, x ∈ C'.T → x ∈ C.T) (hH : ∀ x, x ∈ C'.H → x ∈ C.H) {a b : Node}
    (h : cn_Bad o C' a b) : cn_Bad o C a b := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩
  · exact Or.inl ⟨hT a h1, h2⟩
  · exact Or.inr (Or.inl ⟨hH a h1, h2⟩)
  · exact Or.inr (Or.inr ⟨hH a h1, h2, h3, hT b h4⟩)

/-! ## Paths -/

/-- Paths lift along a map: if every `E`-edge from `a` to `b` maps under `f` to an
`E'`-path from `f a` to `f b`, then every `Relation.ReflTransGen E` path from `x`
to `y` gives a `Relation.ReflTransGen E'` path from `f x` to `f y`. -/
private theorem cn_lift {α : Type} {E E' : α → α → Prop} (f : α → α)
    (h : ∀ a b, E a b → Relation.ReflTransGen E' (f a) (f b)) {x y : α}
    (hxy : Relation.ReflTransGen E x y) : Relation.ReflTransGen E' (f x) (f y) := by
  induction hxy with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.trans (h _ _ hbc)

/-- The identity case of `cn_lift`: if every `E`-edge gives an `E'`-path between
the same endpoints, then every `Relation.ReflTransGen E` path from `x` to `y` is
a `Relation.ReflTransGen E'` path from `x` to `y`. -/
private theorem cn_lift0 {α : Type} {E E' : α → α → Prop}
    (h : ∀ a b, E a b → Relation.ReflTransGen E' a b) {x y : α}
    (hxy : Relation.ReflTransGen E x y) : Relation.ReflTransGen E' x y := by
  induction hxy with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.trans (h _ _ hbc)

/-- A symmetric relation reverses paths: if `E` is symmetric, then a
`Relation.ReflTransGen E` path from `x` to `y` yields one from `y` to `x`. -/
private theorem cn_rev {α : Type} {E : α → α → Prop} (hs : ∀ a b, E a b → E b a)
    {x y : α} (hxy : Relation.ReflTransGen E x y) : Relation.ReflTransGen E y x := by
  induction hxy with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (hs _ _ hbc) ih

/-- Equal endpoints give a trivial `Relation.ReflTransGen E` path: if `x = y`,
then `Relation.ReflTransGen E x y` holds by reflexivity, for any relation `E`. -/
private theorem cn_rtg_of_eq {α : Type} {E : α → α → Prop} {x y : α} (h : x = y) :
    Relation.ReflTransGen E x y := by
  subst h
  exact Relation.ReflTransGen.refl

/-- A walk of the lattice inside `S` is a path of any relation that holds on its edges. -/
private theorem cn_walk (S : Set Node) (R : Node → Node → Prop)
    (hR : ∀ a b, a ∈ S → b ∈ S → lattice.Adj a b → R a b) {u v : S}
    (q : (induced S).Walk u v) : Relation.ReflTransGen R u.1 v.1 := by
  induction q with
  | @nil x => exact Relation.ReflTransGen.refl
  | @cons a b d hab _ ih => exact Relation.ReflTransGen.head (hR a.1 b.1 a.2 b.2 hab) ih

/-- Connectivity transfers along a map of the nodes that sends reliable edges to paths. -/
private theorem cn_RC_map (o : LocalOrientation) (C C' : cn_Cfg) (f : Node → Node)
    (hf : ∀ x, x ∈ C'.S → x ∈ C.S ∧ f x = x)
    (hE : ∀ a b, cn_E o C a b → Relation.ReflTransGen (cn_E o C') (f a) (f b))
    (hc : cn_RC o C) : cn_RC o C' := by
  intro x hx y hy
  have h1 := cn_lift f hE (hc x (hf x hx).1 y (hf y hy).1)
  rw [(hf x hx).2, (hf y hy).2] at h1
  exact h1

/-- Connectivity transfers when every reliable edge becomes a path. -/
private theorem cn_RC_id (o : LocalOrientation) (C C' : cn_Cfg)
    (hS : ∀ x, x ∈ C'.S → x ∈ C.S)
    (hE : ∀ a b, cn_E o C a b → Relation.ReflTransGen (cn_E o C') a b)
    (hc : cn_RC o C) : cn_RC o C' := by
  intro x hx y hy
  exact cn_lift0 hE (hc x (hS x hx) y (hS y hy))

/-! ## The five abstract transitions -/

/-- **Nothing is lost**: same support, fewer faller tops and headless tails. -/
private theorem cn_RC_mono (o : LocalOrientation) (C C' : cn_Cfg)
    (hS1 : ∀ x, x ∈ C'.S → x ∈ C.S) (hS2 : ∀ x, x ∈ C.S → x ∈ C'.S)
    (hT : ∀ x, x ∈ C'.T → x ∈ C.T) (hH : ∀ x, x ∈ C'.H → x ∈ C.H)
    (hc : cn_RC o C) : cn_RC o C' := by
  refine cn_RC_id o C C' hS1 ?_ hc
  intro a b hab
  exact Relation.ReflTransGen.single
    ⟨hS2 a hab.1, hS2 b hab.2.1, hab.2.2.1, fun hx => hab.2.2.2.1 (cn_Bad_mono hT hH hx),
      fun hx => hab.2.2.2.2 (cn_Bad_mono hT hH hx)⟩

/-- **A new faller top** at `h` whose view shows nothing in the row above except, possibly, a
headless tail at `h + NW + W`, and no headless tail at `h + W`. -/
private theorem cn_RC_look (o : LocalOrientation) (C C' : cn_Cfg) (h : Node)
    (hS1 : ∀ x, x ∈ C'.S → x ∈ C.S) (hS2 : ∀ x, x ∈ C.S → x ∈ C'.S)
    (hT : ∀ x, x ∈ C'.T → x ∈ C.T ∨ x = h) (hH : ∀ x, x ∈ C'.H → x ∈ C.H)
    (hF1 : ∀ b, b ∈ C.S → cn_v o b = cn_v o h + 1 →
      cn_u o b = cn_u o h ∨ cn_u o b = cn_u o h + 1 → False)
    (hF3 : ∀ b, b ∈ C.S → cn_v o b = cn_v o h + 1 → cn_u o b = cn_u o h - 1 → b ∈ C.H)
    (hF4 : ∀ b, b ∈ C.H → cn_u o b = cn_u o h - 1 → cn_v o b = cn_v o h → False)
    (hc : cn_RC o C) : cn_RC o C' := by
  have key : ∀ a b, cn_E o C a b → ¬ cn_Bad o C' a b := by
    rintro a b ⟨-, hbS, ⟨k1, k2, -, -⟩, hB1, hB2⟩
      (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩)
    · rcases hT a h1 with h5 | h5
      · exact hB1 (Or.inl ⟨h5, h2⟩)
      · have e1 : cn_u o a = cn_u o h := by rw [h5]
        have e2 : cn_v o a = cn_v o h := by rw [h5]
        by_cases h6 : cn_u o b = cn_u o h - 1
        · exact hB2 (Or.inr (Or.inl ⟨hF3 b hbS (by omega) h6, by omega, by omega⟩))
        · exact hF1 b hbS (by omega) (by omega)
    · exact hB1 (Or.inr (Or.inl ⟨hH a h1, h2⟩))
    · rcases hT b h4 with h5 | h5
      · exact hB1 (Or.inr (Or.inr ⟨hH a h1, h2, h3, h5⟩))
      · have e1 : cn_u o b = cn_u o h := by rw [h5]
        have e2 : cn_v o b = cn_v o h := by rw [h5]
        exact hF4 a (hH a h1) (by omega) (by omega)
  refine cn_RC_id o C C' hS1 ?_ hc
  intro a b hab
  exact Relation.ReflTransGen.single
    ⟨hS2 a hab.1, hS2 b hab.2.1, hab.2.2.1, key a b hab, key b a (cn_E_symm hab)⟩

/-- **A new node** `t`, East or South-East of the head `h`, joins the support. -/
private theorem cn_RC_grow (o : LocalOrientation) (C C' : cn_Cfg) (h t : Node)
    (ht : (cn_u o t = cn_u o h + 1 ∧ cn_v o t = cn_v o h) ∨
      (cn_u o t = cn_u o h ∧ cn_v o t = cn_v o h - 1))
    (hhS : h ∈ C.S) (htS : t ∉ C.S)
    (hS1 : ∀ x, x ∈ C'.S → x ∈ C.S ∨ x = t) (hS2 : ∀ x, x ∈ C.S → x ∈ C'.S)
    (htS' : t ∈ C'.S) (hT : ∀ x, x ∈ C'.T → x ∈ C.T) (htT : t ∉ C'.T)
    (hH : ∀ x, x ∈ C'.H → x ∈ C.H ∨ x = t) (hhH : h ∉ C'.H)
    (hc : cn_RC o C) : cn_RC o C' := by
  have key : ∀ a b, cn_E o C a b → ¬ cn_Bad o C' a b := by
    rintro a b ⟨haS, -, -, hB1, -⟩ (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩)
    · exact hB1 (Or.inl ⟨hT a h1, h2⟩)
    · rcases hH a h1 with h5 | h5
      · exact hB1 (Or.inr (Or.inl ⟨h5, h2⟩))
      · rw [h5] at haS
        exact htS haS
    · rcases hH a h1 with h5 | h5
      · exact hB1 (Or.inr (Or.inr ⟨h5, h2, h3, hT b h4⟩))
      · rw [h5] at haS
        exact htS haS
  have hold : ∀ x, x ∈ C.S → ∀ y, y ∈ C.S → Relation.ReflTransGen (cn_E o C') x y := by
    intro x hx y hy
    refine cn_lift0 ?_ (hc x hx y hy)
    intro a b hab
    exact Relation.ReflTransGen.single
      ⟨hS2 a hab.1, hS2 b hab.2.1, hab.2.2.1, key a b hab, key b a (cn_E_symm hab)⟩
  have hE1 : cn_E o C' h t := by
    refine ⟨hS2 h hhS, htS', ⟨by omega, by omega, by omega, by omega⟩, ?_, ?_⟩
    · rintro (⟨-, h2⟩ | ⟨h1, -⟩ | ⟨h1, -⟩)
      · omega
      · exact hhH h1
      · exact hhH h1
    · rintro (⟨h1, -⟩ | ⟨-, h2, -⟩ | ⟨-, h2, -⟩)
      · exact htT h1
      · omega
      · omega
  have key2 : ∀ x, x ∈ C'.S →
      Relation.ReflTransGen (cn_E o C') h x ∧ Relation.ReflTransGen (cn_E o C') x h := by
    intro x hx
    rcases hS1 x hx with h1 | h1
    · exact ⟨hold h hhS x h1, hold x h1 h hhS⟩
    · rw [h1]
      exact ⟨Relation.ReflTransGen.single hE1, Relation.ReflTransGen.single (cn_E_symm hE1)⟩
  intro x hx y hy
  exact (key2 x hx).2.trans (key2 y hy).1

/-- **A head slides** from `h` to `m` (East or South-East of `h`) and `h` stays in the support as a
headless tail: the edges lost at `h` have detours through `m`. -/
private theorem cn_RC_slide (o : LocalOrientation) (C C' : cn_Cfg) (h m : Node)
    (hm : (cn_u o m = cn_u o h + 1 ∧ cn_v o m = cn_v o h) ∨
      (cn_u o m = cn_u o h ∧ cn_v o m = cn_v o h - 1))
    (hS1 : ∀ x, x ∈ C'.S → x ∈ C.S) (hS2 : ∀ x, x ∈ C.S → x ∈ C'.S)
    (hmS : m ∈ C'.S) (hT : ∀ x, x ∈ C'.T → x ∈ C.T) (hhT : h ∉ C'.T) (hmT : m ∉ C'.T)
    (hH : ∀ x, x ∈ C'.H → x ∈ C.H ∨ x = h) (hmH : m ∉ C'.H)
    (hc : cn_RC o C) : cn_RC o C' := by
  have hE1 : h ∈ C.S → cn_E o C' h m := by
    intro hhS
    refine ⟨hS2 h hhS, hmS, ⟨by omega, by omega, by omega, by omega⟩, ?_, ?_⟩
    · rintro (⟨h1, -⟩ | ⟨-, h2, h3⟩ | ⟨-, -, -, h4⟩)
      · exact hhT h1
      · omega
      · exact hmT h4
    · rintro (⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩)
      · exact hmT h1
      · exact hmH h1
      · exact hmH h1
  have hBm : ∀ b, ¬ cn_Bad o C' m b := by
    rintro b (⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩)
    · exact hmT h1
    · exact hmH h1
    · exact hmH h1
  have key : ∀ a b, cn_E o C a b → cn_Bad o C' a b →
      Relation.ReflTransGen (cn_E o C') a b := by
    rintro a b ⟨haS, hbS, -, hB1, hB2⟩ (⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩)
    · exact (hB1 (Or.inl ⟨hT a h1, h2⟩)).elim
    · rcases hH a h1 with h5 | h5
      · exact (hB1 (Or.inr (Or.inl ⟨h5, h2, h3⟩))).elim
      · have e1 : cn_u o a = cn_u o h := by rw [h5]
        have e2 : cn_v o a = cn_v o h := by rw [h5]
        have hE2 : cn_E o C' m b := by
          refine ⟨hmS, hS2 b hbS, ⟨by omega, by omega, by omega, by omega⟩, hBm b, ?_⟩
          rintro (⟨h6, -⟩ | ⟨-, h7, -⟩ | ⟨-, h7, -⟩)
          · exact hB2 (Or.inl ⟨hT b h6, by omega⟩)
          · omega
          · omega
        rw [h5] at haS
        rw [h5]
        exact (Relation.ReflTransGen.single (hE1 haS)).tail hE2
    · rcases hH a h1 with h5 | h5
      · exact (hB1 (Or.inr (Or.inr ⟨h5, h2, h3, hT b h4⟩))).elim
      · have e1 : cn_u o a = cn_u o h := by rw [h5]
        have e2 : cn_v o a = cn_v o h := by rw [h5]
        rw [h5] at haS
        rw [h5]
        rcases hm with ⟨m1, m2⟩ | ⟨m1, m2⟩
        · have hbm : b = m := cn_inj o b m (by omega) (by omega)
          rw [hbm] at h4
          exact absurd h4 hmT
        · have hE2 : cn_E o C' m b := by
            refine ⟨hmS, hS2 b hbS, ⟨by omega, by omega, by omega, by omega⟩, hBm b, ?_⟩
            rintro (⟨-, h7⟩ | ⟨-, h7, -⟩ | ⟨-, h7, -⟩)
            · omega
            · omega
            · omega
          exact (Relation.ReflTransGen.single (hE1 haS)).tail hE2
  refine cn_RC_id o C C' hS1 ?_ hc
  intro a b hab
  by_cases h1 : cn_Bad o C' a b
  · exact key a b hab h1
  · by_cases h2 : cn_Bad o C' b a
    · exact cn_rev (E := cn_E o C') (fun _ _ hxy => cn_E_symm hxy)
        (key b a (cn_E_symm hab) h2)
    · exact Relation.ReflTransGen.single ⟨hS2 a hab.1, hS2 b hab.2.1, hab.2.2.1, h1, h2⟩

/-- The map that sends the freed node to the new head. -/
def cn_sw (h m : Node) (x : Node) : Node := if x = h then m else x

/-- The switch `cn_sw h m` sends `h` to `m`: if `x = h`, then `cn_sw h m x = m`. -/
private theorem cn_sw_eq (h m : Node) {x : Node} (hx : x = h) : cn_sw h m x = m := by
  unfold cn_sw
  exact ite_eq_left hx

/-- The switch `cn_sw h m` fixes every node other than `h`: if `x ≠ h`, then
`cn_sw h m x = x`. -/
private theorem cn_sw_ne (h m : Node) {x : Node} (hx : x ≠ h) : cn_sw h m x = x := by
  unfold cn_sw
  exact ite_eq_right hx

/-- **A faller top `h` falls** to `m = h + SE` and `h` leaves the support: every reliable
neighbour of `h` is a reliable neighbour of `m`. -/
private theorem cn_RC_drop (o : LocalOrientation) (C C' : cn_Cfg) (h m : Node)
    (hm1 : cn_u o m = cn_u o h) (hm2 : cn_v o m = cn_v o h - 1) (hhT : h ∈ C.T)
    (hS1 : ∀ x, x ∈ C'.S → x ∈ C.S ∧ x ≠ h)
    (hS2 : ∀ x, x ∈ C.S → x ≠ h → x ∈ C'.S)
    (hmS : m ∈ C'.S) (hT : ∀ x, x ∈ C'.T → x ∈ C.T) (hmT : m ∉ C'.T)
    (hH : ∀ x, x ∈ C'.H → x ∈ C.H) (hmH : m ∉ C'.H)
    (hc : cn_RC o C) : cn_RC o C' := by
  have key : ∀ b, cn_E o C h b → b ≠ h → cn_E o C' m b := by
    rintro b ⟨-, hbS, ⟨k1, k2, k3, k4⟩, hB1, hB2⟩ hbh
    have hv : cn_v o b ≠ cn_v o h + 1 := fun hv => hB1 (Or.inl ⟨hhT, hv⟩)
    refine ⟨hmS, hS2 b hbS hbh, ⟨by omega, by omega, by omega, by omega⟩, ?_, ?_⟩
    · rintro (⟨h6, -⟩ | ⟨h6, -⟩ | ⟨h6, -⟩)
      · exact hmT h6
      · exact hmH h6
      · exact hmH h6
    · rintro (⟨-, h7⟩ | ⟨h6, h7, h8⟩ | ⟨-, -, -, h9⟩)
      · omega
      · exact hB2 (Or.inr (Or.inr ⟨hH b h6, by omega, by omega, hhT⟩))
      · exact hmT h9
  refine cn_RC_map o C C' (cn_sw h m)
    (fun x hx => ⟨(hS1 x hx).1, cn_sw_ne h m (hS1 x hx).2⟩) ?_ hc
  intro a b hab
  by_cases ha : a = h
  · by_cases hb : b = h
    · exact cn_rtg_of_eq ((cn_sw_eq h m ha).trans (cn_sw_eq h m hb).symm)
    · rw [cn_sw_eq h m ha, cn_sw_ne h m hb]
      rw [ha] at hab
      exact Relation.ReflTransGen.single (key b hab hb)
  · by_cases hb : b = h
    · rw [cn_sw_ne h m ha, cn_sw_eq h m hb]
      have hba := cn_E_symm hab
      rw [hb] at hba
      exact Relation.ReflTransGen.single (cn_E_symm (key a hba ha))
    · rw [cn_sw_ne h m ha, cn_sw_ne h m hb]
      exact Relation.ReflTransGen.single
        ⟨hS2 a hab.1 ha, hS2 b hab.2.1 hb, hab.2.2.1,
          fun hx => hab.2.2.2.1 (cn_Bad_mono hT hH hx),
          fun hx => hab.2.2.2.2 (cn_Bad_mono hT hH hx)⟩

/-! ## The configuration of a state -/

/-- A **faller top**: the head of a particle expanded toward the frame's South-East, or contracted
and holding a decision to expand there. -/
def cn_top {n : ℕ} (o : LocalOrientation) (c : Fin n → Silbot.Shape)
    (p : Fin n → Option Silbot.Decision) (x : Node) : Prop :=
  ∃ i, (c i).head = x ∧ ((c i).tail = some (x + seDir o) ∨
    ((c i).tail = none ∧ p i = some (Silbot.Decision.toward (x + seDir o))))

/-- The support, the faller tops and the headless tails of shapes with pending decisions. -/
def cn_cfg {n : ℕ} (o : LocalOrientation) (c : Fin n → Silbot.Shape)
    (p : Fin n → Option Silbot.Decision) : cn_Cfg :=
  ⟨Silbot.support c, {x | cn_top o c p x}, {x | Silbot.semiOccupied c x}⟩

/-- Membership in the support component of `cn_cfg o c p` is exactly being
occupied or semi-occupied: `x ∈ (cn_cfg o c p).S` iff `Silbot.occupiedAt c x`
or `Silbot.semiOccupied c x`. The pending decisions `p` do not affect `S`. -/
private theorem cn_mem_S {n : ℕ} (o : LocalOrientation) (c : Fin n → Silbot.Shape)
    (p : Fin n → Option Silbot.Decision) (x : Node) :
    x ∈ (cn_cfg o c p).S ↔ (Silbot.occupiedAt c x ∨ Silbot.semiOccupied c x) :=
  Iff.rfl

private theorem cn_mem_T {n : ℕ} (o : LocalOrientation) (c : Fin n → Silbot.Shape)
    (p : Fin n → Option Silbot.Decision) (x : Node) :
    x ∈ (cn_cfg o c p).T ↔ cn_top o c p x :=
  Iff.rfl

private theorem cn_mem_H {n : ℕ} (o : LocalOrientation) (c : Fin n → Silbot.Shape)
    (p : Fin n → Option Silbot.Decision) (x : Node) :
    x ∈ (cn_cfg o c p).H ↔ Silbot.semiOccupied c x :=
  Iff.rfl

private theorem cn_upd_self {n : ℕ} {β : Type} (f : Fin n → β) (j : Fin n) (v : β) :
    Function.update f j v j = v :=
  Function.update_self j v f

private theorem cn_upd_ne {n : ℕ} {β : Type} (f : Fin n → β) (j : Fin n) (v : β) {i : Fin n}
    (hij : i ≠ j) : Function.update f j v i = f i :=
  Function.update_of_ne hij v f

/-- The node of a tail is in the support. -/
private theorem cn_tail_supp {n : ℕ} (c : Fin n → Silbot.Shape) {i : Fin n} {x : Node}
    (h : (c i).tail = some x) : Silbot.occupiedAt c x ∨ Silbot.semiOccupied c x := by
  by_cases hx : Silbot.occupiedAt c x
  · exact Or.inl hx
  · exact Or.inr ⟨hx, i, h⟩

/-- A well-formed expanded shape has its tail on a neighbour of its head. -/
private theorem cn_wf {s : Silbot.Shape} {x : Node} (hs : s.WellFormed) (ht : s.tail = some x) :
    lattice.Adj s.head x := by
  obtain ⟨hd, tl⟩ := s
  have ht' : tl = some x := ht
  subst ht'
  exact hs

/-! ## What a look sees -/

/-- The decision WRain takes in the common frame: stay, East (the particle is `Pointed`) or
South-East (it is neither `Near` nor `Upper`). -/
private theorem cn_dec (o o' : LocalOrientation) (h : o'.toGlobal = o.toGlobal)
    (s : Silbot.Shape) (v : Silbot.View) :
    Silbot.resolve s o' (wrain v) = .stay ∨
      (Silbot.resolve s o' (wrain v) = .toward (s.head + eDir o) ∧ PointedV v) ∨
      (Silbot.resolve s o' (wrain v) = .toward (s.head + seDir o) ∧ ¬ NearV v ∧
        ¬ UpperV v) := by
  unfold wrain
  split_ifs with h1 h2 h3
  · exact Or.inl rfl
  · refine Or.inr (Or.inl ⟨?_, h2⟩)
    show Silbot.Decision.toward (s.head + dirVec (o'.toGlobal 0)) =
      Silbot.Decision.toward (s.head + dirVec (o.toGlobal 0))
    rw [h]
  · refine Or.inr (Or.inr ⟨?_, h1, h3.1⟩)
    show Silbot.Decision.toward (s.head + dirVec (o'.toGlobal 5)) =
      Silbot.Decision.toward (s.head + dirVec (o.toGlobal 5))
    rw [h]
  · exact Or.inl rfl

/-- A contracted particle that is `Pointed` has another particle expanded onto its head. -/
private theorem cn_pointed {n : ℕ} (c : Fin n → Silbot.Shape) (hv : Silbot.Valid c) (i : Fin n)
    (o' : LocalOrientation) (hc : (c i).tail = none)
    (hp : PointedV (Silbot.look Silbot.lineReading.sensing c i o')) :
    ∃ k, (c k).tail = some (c i).head :=
  dup_pointed c hv i o' hc hp

private theorem cn_look_congr {n : ℕ} (c : Fin n → Silbot.Shape) (i : Fin n)
    {o1 o2 : LocalOrientation} (h : o1.toGlobal = o2.toGlobal) :
    Silbot.look Silbot.lineReading.sensing c i o1 =
      Silbot.look Silbot.lineReading.sensing c i o2 := by
  unfold Silbot.look Amp.neighbour
  rw [h]

/-- A head reads as occupied. -/
private theorem cn_occ {n : ℕ} {c : Fin n → Silbot.Shape} {x : Node}
    (hx : Silbot.occupiedAt c x) : Occ (Silbot.cell Silbot.lineReading.sensing c x) := by
  unfold Silbot.cell
  by_cases h1 : ∃ i, (c i).head = x ∧ (c i).contracted
  · rw [ite_eq_left h1]
    exact Or.inl rfl
  · rw [ite_eq_right h1, ite_eq_left hx]
    exact Or.inr rfl

private theorem cn_near_occ {n : ℕ} (c : Fin n → Silbot.Shape) (i : Fin n)
    (o' : LocalOrientation) (d : ZMod 6)
    (h : Silbot.occupiedAt c ((c i).head + dirVec (o'.toGlobal d))) :
    Occ ((Silbot.look Silbot.lineReading.sensing c i o').near d) :=
  cn_occ (x := (c i).head + dirVec (o'.toGlobal d)) h

private theorem cn_far_occ {n : ℕ} (c : Fin n → Silbot.Shape) (i : Fin n)
    (o' : LocalOrientation) (d e : ZMod 6)
    (h : Silbot.occupiedAt c ((c i).head + dirVec (o'.toGlobal d) + dirVec (o'.toGlobal e))) :
    Occ ((Silbot.look Silbot.lineReading.sensing c i o').far d e) := by
  have h1 : Silbot.lineReading.sensing.twoHop = true := rfl
  have h2 : Occ (if Silbot.lineReading.sensing.twoHop then Silbot.cell Silbot.lineReading.sensing c
      ((c i).head + dirVec (o'.toGlobal d) + dirVec (o'.toGlobal e)) else Silbot.Cell.hidden) := by
    rw [ite_eq_left h1]
    exact cn_occ h
  exact h2

/-- A particle that is not `Near` has no headless tail on a neighbour of its head. -/
private theorem cn_not_near {n : ℕ} (c : Fin n → Silbot.Shape) (hv : Silbot.Valid c) (i : Fin n)
    (o' : LocalOrientation) (hN : ¬ NearV (Silbot.look Silbot.lineReading.sensing c i o'))
    (d : ZMod 6) : ¬ Silbot.semiOccupied c ((c i).head + dirVec (o'.toGlobal d)) := by
  rintro ⟨hocc, k, hk⟩
  obtain ⟨g, hg⟩ := (cn_adj_iff _ _).1 (SimpleGraph.Adj.symm (cn_wf (hv.1 k) hk))
  obtain ⟨e, he⟩ := cn_surj o' g
  have hg2 : (c k).head = (c i).head + dirVec (o'.toGlobal d) + dirVec (o'.toGlobal e) := by
    rw [he]
    exact hg
  have hne : (Silbot.look Silbot.lineReading.sensing c i o').near d = Silbot.Cell.empty :=
    (Silbot.empty_readings c ((c i).head + dirVec (o'.toGlobal d)) hocc true).1
  have hed : Silbot.edgeOccupied c ((c i).head + dirVec (o'.toGlobal d))
      ((c i).head + dirVec (o'.toGlobal d) + dirVec (o'.toGlobal e)) :=
    ⟨k, Or.inr ⟨hg2, hk⟩⟩
  refine hN ⟨d, hne, e, ?_⟩
  simp only [Silbot.look]
  rw [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨rfl, hed⟩

/-! ## One step -/

/-- The outcomes of a move: nothing, a contraction into the (free) tail, an expansion. -/
private theorem cn_move_cases {n : ℕ} (c : Fin n → Silbot.Shape) (j : Fin n)
    (a : Silbot.Decision) :
    Silbot.moveShape c j a = c j ∨
      (∃ w, (c j).tail = some w ∧ ¬ Silbot.occupiedAt c w ∧
        Silbot.moveShape c j a = ⟨w, none⟩) ∨
      (∃ x, (c j).tail = none ∧ a = .toward x ∧
        Silbot.moveShape c j a = ⟨(c j).head, some x⟩) :=
  dup_move_cases c j a

/-- One step of a run: nothing changes, a look records a decision, or a move updates one
particle. -/
private theorem cn_step_eq {n : ℕ} (s : Silbot.State (Fin n)) (ors : Fin n → LocalOrientation)
    (e : Silbot.Event (Fin n)) :
    ((s.step wrain Silbot.lineReading.sensing ors e).shape = s.shape ∧
        (s.step wrain Silbot.lineReading.sensing ors e).pending = s.pending) ∨
      (∃ j, s.pending j = none ∧
        (s.step wrain Silbot.lineReading.sensing ors e).shape = s.shape ∧
        (s.step wrain Silbot.lineReading.sensing ors e).pending = Function.update s.pending j
          (some (Silbot.resolve (s.shape j) (ors j)
            (wrain (Silbot.look Silbot.lineReading.sensing s.shape j (ors j)))))) ∨
      (∃ j a, s.pending j = some a ∧
        (s.step wrain Silbot.lineReading.sensing ors e).shape =
          Function.update s.shape j (Silbot.moveShape s.shape j a) ∧
        (s.step wrain Silbot.lineReading.sensing ors e).pending =
          Function.update s.pending j none) :=
  dup_step_eq s ors e

/-! ## Pushers -/

/-- **Pushers**: a particle expanded toward the frame's East, or contracted and holding a decision
toward it, has another particle expanded onto its head. -/
def cn_Push {n : ℕ} (o : LocalOrientation) (s : Silbot.State (Fin n)) : Prop :=
  ∀ i, ((s.shape i).tail = some ((s.shape i).head + eDir o) ∨
      ((s.shape i).tail = none ∧ s.pending i = some (.toward ((s.shape i).head + eDir o)))) →
    ∃ k, (s.shape k).tail = some (s.shape i).head

private theorem cn_push_run (w : MatterInstance) (hw : Start w) (r : Silbot.Run (Fin w.n))
    (o : LocalOrientation) (ho : Framed r o) (t : ℕ) : cn_Push o (st w r t) :=
  dup_push_run w hw r o ho t

/-! ## The invariant through one step -/

/-- The start: no faller top, no headless tail, and the lattice edges are king edges. -/
private theorem cn_base (o : LocalOrientation) (w : MatterInstance) (hw : Start w) :
    cn_RC o (cn_cfg o w.init (fun _ => none)) := by
  have hT : ∀ x, x ∉ (cn_cfg o w.init (fun _ => none)).T := by
    intro x hx
    obtain ⟨i, -, h1 | ⟨-, h1⟩⟩ := (cn_mem_T o w.init (fun _ => none) x).1 hx
    · rw [hw.2.2.2 i] at h1
      cases h1
    · cases h1
  have hH : ∀ x, x ∉ (cn_cfg o w.init (fun _ => none)).H := by
    intro x hx
    obtain ⟨-, i, h1⟩ := (cn_mem_H o w.init (fun _ => none) x).1 hx
    rw [hw.2.2.2 i] at h1
    cases h1
  have hB : ∀ a b, ¬ cn_Bad o (cn_cfg o w.init (fun _ => none)) a b := by
    rintro a b (⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩)
    · exact hT a h1
    · exact hH a h1
    · exact hH a h1
  have hSO : Silbot.support w.init = w.occupied := Silbot.support_eq_occupiedNodes w.init
  have hmem : ∀ a, a ∈ w.occupied → a ∈ (cn_cfg o w.init (fun _ => none)).S := by
    intro a ha
    rw [← hSO] at ha
    exact ha
  intro x hx y hy
  have hx' : x ∈ w.occupied := by
    rw [← hSO]
    exact hx
  have hy' : y ∈ w.occupied := by
    rw [← hSO]
    exact hy
  obtain ⟨q⟩ := SimpleGraph.Connected.preconnected hw.2.1 ⟨x, hx'⟩ ⟨y, hy'⟩
  exact cn_walk w.occupied (cn_E o (cn_cfg o w.init (fun _ => none)))
    (fun a b ha hb hab => ⟨hmem a ha, hmem b hb, cn_adjK o hab, hB a b, hB b a⟩) q

/-- A change of the pending decisions that creates no faller top. -/
private theorem cn_pend {n : ℕ} (o : LocalOrientation) (c : Fin n → Silbot.Shape)
    (p p' : Fin n → Option Silbot.Decision) (j : Fin n) (hpne : ∀ i, i ≠ j → p' i = p i)
    (hpj : p' j ≠ some (Silbot.Decision.toward ((c j).head + seDir o)))
    (hc : cn_RC o (cn_cfg o c p)) : cn_RC o (cn_cfg o c p') := by
  refine cn_RC_mono o (cn_cfg o c p) (cn_cfg o c p') (fun x hx => hx) (fun x hx => hx) ?_
    (fun x hx => hx) hc
  intro x hx
  obtain ⟨i, hi, h1⟩ := (cn_mem_T o c p' x).1 hx
  refine (cn_mem_T o c p x).2 ⟨i, hi, ?_⟩
  rcases h1 with h1 | ⟨h1, h2⟩
  · exact Or.inl h1
  · by_cases hij : i = j
    · exfalso
      rw [hij] at hi h2
      rw [← hi] at h2
      exact hpj h2
    · rw [hpne i hij] at h2
      exact Or.inr ⟨h1, h2⟩

/-- A look that decides South-East: the particle is neither `Near` nor `Upper`. -/
private theorem cn_look_se {n : ℕ} (o : LocalOrientation) (c : Fin n → Silbot.Shape)
    (p p' : Fin n → Option Silbot.Decision) (hv : Silbot.Valid c) (j : Fin n)
    (hpne : ∀ i, i ≠ j → p' i = p i)
    (hN : ¬ NearV (Silbot.look Silbot.lineReading.sensing c j o))
    (hU : ¬ UpperV (Silbot.look Silbot.lineReading.sensing c j o))
    (hc : cn_RC o (cn_cfg o c p)) : cn_RC o (cn_cfg o c p') := by
  obtain ⟨u1, v1, u2, v2, u3, v3, -, -⟩ := cn_dirs o
  refine cn_RC_look o (cn_cfg o c p) (cn_cfg o c p') (c j).head (fun x hx => hx) (fun x hx => hx)
    ?_ (fun x hx => hx) ?_ ?_ ?_ hc
  · intro x hx
    obtain ⟨i, hi, h1⟩ := (cn_mem_T o c p' x).1 hx
    by_cases hij : i = j
    · rw [hij] at hi
      exact Or.inr hi.symm
    · refine Or.inl ((cn_mem_T o c p x).2 ⟨i, hi, ?_⟩)
      rcases h1 with h1 | ⟨h1, h2⟩
      · exact Or.inl h1
      · rw [hpne i hij] at h2
        exact Or.inr ⟨h1, h2⟩
  · intro b hb hbv hbu
    rcases hbu with hbu | hbu
    · have hb2 : b = (c j).head + dirVec (o.toGlobal 2) :=
        cn_inj o _ _ (by rw [cn_u_add, u2]; omega) (by rw [cn_v_add, v2]; omega)
      rw [hb2] at hb
      rcases (cn_mem_S o c p _).1 hb with h1 | h1
      · exact hU (Or.inr (Or.inr (Or.inr (Or.inl (cn_near_occ c j o 2 h1)))))
      · exact cn_not_near c hv j o hN 2 h1
    · have hb2 : b = (c j).head + dirVec (o.toGlobal 1) :=
        cn_inj o _ _ (by rw [cn_u_add, u1]; omega) (by rw [cn_v_add, v1]; omega)
      rw [hb2] at hb
      rcases (cn_mem_S o c p _).1 hb with h1 | h1
      · exact hU (Or.inr (Or.inr (Or.inr (Or.inr (cn_near_occ c j o 1 h1)))))
      · exact cn_not_near c hv j o hN 1 h1
  · intro b hb hbv hbu
    have hb2 : b = (c j).head + dirVec (o.toGlobal 2) + dirVec (o.toGlobal 3) :=
      cn_inj o _ _ (by rw [cn_u_add, cn_u_add, u2, u3]; omega)
        (by rw [cn_v_add, cn_v_add, v2, v3]; omega)
    rcases (cn_mem_S o c p b).1 hb with h1 | h1
    · rw [hb2] at h1
      exact (hU (Or.inr (Or.inr (Or.inl (cn_far_occ c j o 2 3 h1))))).elim
    · exact (cn_mem_H o c p b).2 h1
  · intro b hb hbu hbv
    have hb2 : b = (c j).head + dirVec (o.toGlobal 3) :=
      cn_inj o _ _ (by rw [cn_u_add, u3]; omega) (by rw [cn_v_add, v3]; omega)
    rw [hb2] at hb
    exact cn_not_near c hv j o hN 3 ((cn_mem_H o c p _).1 hb)

/-- A look keeps the invariant. -/
private theorem cn_look {n : ℕ} (o : LocalOrientation) (c : Fin n → Silbot.Shape)
    (p : Fin n → Option Silbot.Decision) (hv : Silbot.Valid c) (j : Fin n)
    (o' : LocalOrientation) (ho' : o'.toGlobal = o.toGlobal) (hc : cn_RC o (cn_cfg o c p)) :
    cn_RC o (cn_cfg o c (Function.update p j (some (Silbot.resolve (c j) o'
      (wrain (Silbot.look Silbot.lineReading.sensing c j o')))))) := by
  obtain ⟨-, -, -, -, hES, -⟩ := cn_frame o
  have hpne : ∀ d : Silbot.Decision, ∀ i, i ≠ j → Function.update p j (some d) i = p i :=
    fun d i hij => cn_upd_ne p j (some d) hij
  rcases cn_dec o o' ho' (c j) (Silbot.look Silbot.lineReading.sensing c j o') with
    hd | ⟨hd, -⟩ | ⟨hd, hN, hU⟩
  · rw [hd]
    refine cn_pend o c p (Function.update p j (some Silbot.Decision.stay)) j (hpne _)
      (fun h1 => ?_) hc
    rw [cn_upd_self] at h1
    cases h1
  · rw [hd]
    refine cn_pend o c p
      (Function.update p j (some (Silbot.Decision.toward ((c j).head + eDir o)))) j (hpne _)
      (fun h1 => ?_) hc
    rw [cn_upd_self] at h1
    exact hES (add_left_cancel (Silbot.Decision.toward.inj (Option.some.inj h1)))
  · rw [hd]
    rw [cn_look_congr c j ho'] at hN hU
    exact cn_look_se o c p
      (Function.update p j (some (Silbot.Decision.toward ((c j).head + seDir o)))) hv j (hpne _)
      hN hU hc

/-- A contraction keeps the invariant. -/
private theorem cn_contract {n : ℕ} (o : LocalOrientation) (c c' : Fin n → Silbot.Shape)
    (p p' : Fin n → Option Silbot.Decision) (hv : Silbot.Valid c) (j : Fin n) (w : Node)
    (hj1 : (c' j).head = w) (hj2 : (c' j).tail = none) (hne : ∀ i, i ≠ j → c' i = c i)
    (hpj : p' j = none) (hpne : ∀ i, i ≠ j → p' i = p i)
    (htl : (c j).tail = some w) (hw : ¬ Silbot.occupiedAt c w)
    (hgood : w = (c j).head + eDir o ∨ w = (c j).head + seDir o)
    (hpush : w = (c j).head + eDir o → ∃ k, (c k).tail = some (c j).head)
    (hc : cn_RC o (cn_cfg o c p)) : cn_RC o (cn_cfg o c' p') := by
  have hcoord := cn_coord o (c j).head w
  have hwh : w ≠ (c j).head := by
    intro h1
    have e1 : cn_u o w = cn_u o (c j).head := by rw [h1]
    have e2 : cn_v o w = cn_v o (c j).head := by rw [h1]
    rcases hgood with h2 | h2
    · have h3 := hcoord.1 h2
      omega
    · have h3 := hcoord.2 h2
      omega
  -- the heads after the contraction
  have hocc1 : ∀ x, Silbot.occupiedAt c' x →
      x = w ∨ (Silbot.occupiedAt c x ∧ x ≠ (c j).head) := by
    rintro x ⟨i, hi⟩
    by_cases hij : i = j
    · rw [hij] at hi
      exact Or.inl (hi.symm.trans hj1)
    · rw [hne i hij] at hi
      exact Or.inr ⟨⟨i, hi⟩, fun hxh => (hv.2 i j hij).1 (hi.trans hxh)⟩
  have hoccw : Silbot.occupiedAt c' w := ⟨j, hj1⟩
  have hocc2 : ∀ x, Silbot.occupiedAt c x → x ≠ (c j).head → Silbot.occupiedAt c' x := by
    rintro x ⟨i, hi⟩ hxh
    have hij : i ≠ j := by
      intro hij
      rw [hij] at hi
      exact hxh hi.symm
    refine ⟨i, ?_⟩
    rw [hne i hij]
    exact hi
  -- the tails after the contraction
  have htail1 : ∀ i x, (c' i).tail = some x → i ≠ j ∧ (c i).tail = some x := by
    intro i x h1
    by_cases hij : i = j
    · rw [hij, hj2] at h1
      cases h1
    · rw [hne i hij] at h1
      exact ⟨hij, h1⟩
  have htail2 : ∀ i x, i ≠ j → (c i).tail = some x → (c' i).tail = some x := by
    intro i x hij h1
    rw [hne i hij]
    exact h1
  -- the support
  have hS1 : ∀ x, x ∈ (cn_cfg o c' p').S → x ∈ (cn_cfg o c p).S := by
    intro x hx
    rcases (cn_mem_S o c' p' x).1 hx with h1 | ⟨-, i, hi⟩
    · rcases hocc1 x h1 with h2 | ⟨h2, -⟩
      · rw [h2]
        exact (cn_mem_S o c p w).2 (Or.inr ⟨hw, j, htl⟩)
      · exact (cn_mem_S o c p x).2 (Or.inl h2)
    · exact (cn_mem_S o c p x).2 (cn_tail_supp c (htail1 i x hi).2)
  have hS2 : ∀ x, x ∈ (cn_cfg o c p).S → x ≠ (c j).head → x ∈ (cn_cfg o c' p').S := by
    intro x hx hxh
    refine (cn_mem_S o c' p' x).2 ?_
    rcases (cn_mem_S o c p x).1 hx with h1 | ⟨h1, i, hi⟩
    · exact Or.inl (hocc2 x h1 hxh)
    · by_cases hxw : x = w
      · rw [hxw]
        exact Or.inl hoccw
      · have hij : i ≠ j := by
          intro hij
          rw [hij, htl] at hi
          exact hxw (Option.some.inj hi).symm
        refine Or.inr ⟨fun h2 => ?_, i, htail2 i x hij hi⟩
        rcases hocc1 x h2 with h3 | ⟨h3, -⟩
        · exact hxw h3
        · exact h1 h3
  have hwS : w ∈ (cn_cfg o c' p').S := (cn_mem_S o c' p' w).2 (Or.inl hoccw)
  -- the faller tops
  have hT : ∀ x, x ∈ (cn_cfg o c' p').T → x ∈ (cn_cfg o c p).T ∧ x ≠ (c j).head := by
    intro x hx
    obtain ⟨i, hi, h1⟩ := (cn_mem_T o c' p' x).1 hx
    by_cases hij : i = j
    · exfalso
      rcases h1 with h1 | ⟨-, h1⟩
      · rw [hij, hj2] at h1
        cases h1
      · rw [hij, hpj] at h1
        cases h1
    · rw [hne i hij] at hi
      refine ⟨(cn_mem_T o c p x).2 ⟨i, hi, ?_⟩, fun hxh => (hv.2 i j hij).1 (hi.trans hxh)⟩
      rcases h1 with h1 | ⟨h1, h2⟩
      · rw [hne i hij] at h1
        exact Or.inl h1
      · rw [hne i hij] at h1
        rw [hpne i hij] at h2
        exact Or.inr ⟨h1, h2⟩
  have hwT : w ∉ (cn_cfg o c' p').T := by
    intro h1
    obtain ⟨i, hi, -⟩ := (cn_mem_T o c p w).1 (hT w h1).1
    exact hw ⟨i, hi⟩
  have hhT : (c j).head ∉ (cn_cfg o c' p').T := fun h1 => (hT _ h1).2 rfl
  -- the headless tails
  have hH : ∀ x, x ∈ (cn_cfg o c' p').H → x ∈ (cn_cfg o c p).H ∨ x = (c j).head := by
    intro x hx
    obtain ⟨h1, i, hi⟩ := (cn_mem_H o c' p' x).1 hx
    by_cases hxh : x = (c j).head
    · exact Or.inr hxh
    · exact Or.inl ((cn_mem_H o c p x).2 ⟨fun h2 => h1 (hocc2 x h2 hxh), i, (htail1 i x hi).2⟩)
  have hwH : w ∉ (cn_cfg o c' p').H := fun h1 => ((cn_mem_H o c' p' w).1 h1).1 hoccw
  by_cases hB : ∃ k, (c k).tail = some (c j).head
  · -- the old node stays in the support, as a headless tail
    obtain ⟨k, hk⟩ := hB
    have hkj : k ≠ j := by
      intro hkj
      rw [hkj, htl] at hk
      exact hwh (Option.some.inj hk)
    have hhS : (c j).head ∈ (cn_cfg o c' p').S := by
      refine (cn_mem_S o c' p' (c j).head).2 (Or.inr ⟨fun h1 => ?_, k, htail2 k _ hkj hk⟩)
      rcases hocc1 _ h1 with h2 | ⟨-, h2⟩
      · exact hwh h2.symm
      · exact h2 rfl
    have hm : (cn_u o w = cn_u o (c j).head + 1 ∧ cn_v o w = cn_v o (c j).head) ∨
        (cn_u o w = cn_u o (c j).head ∧ cn_v o w = cn_v o (c j).head - 1) := by
      rcases hgood with h1 | h1
      · exact Or.inl (hcoord.1 h1)
      · exact Or.inr (hcoord.2 h1)
    refine cn_RC_slide o (cn_cfg o c p) (cn_cfg o c' p') (c j).head w hm hS1 ?_ hwS
      (fun x hx => (hT x hx).1) hhT hwT hH hwH hc
    intro x hx
    by_cases hxh : x = (c j).head
    · rw [hxh]
      exact hhS
    · exact hS2 x hx hxh
  · -- the old node leaves the support: the contraction went South-East
    rcases hgood with h1 | h1
    · exact absurd (hpush h1) hB
    · have hco := hcoord.2 h1
      have htop : (c j).head ∈ (cn_cfg o c p).T :=
        (cn_mem_T o c p (c j).head).2 ⟨j, rfl, Or.inl (by rw [htl, h1])⟩
      refine cn_RC_drop o (cn_cfg o c p) (cn_cfg o c' p') (c j).head w hco.1 hco.2 htop ?_ hS2
        hwS (fun x hx => (hT x hx).1) hwT ?_ hwH hc
      · intro x hx
        refine ⟨hS1 x hx, fun hxh => ?_⟩
        rw [hxh] at hx
        rcases (cn_mem_S o c' p' (c j).head).1 hx with h2 | ⟨-, i, hi⟩
        · rcases hocc1 _ h2 with h3 | ⟨-, h3⟩
          · exact hwh h3.symm
          · exact h3 rfl
        · exact hB ⟨i, (htail1 i _ hi).2⟩
      · intro x hx
        rcases hH x hx with h2 | h2
        · exact h2
        · exfalso
          rw [h2] at hx
          obtain ⟨-, i, hi⟩ := (cn_mem_H o c' p' (c j).head).1 hx
          exact hB ⟨i, (htail1 i _ hi).2⟩

/-- An expansion keeps the invariant. -/
private theorem cn_expand {n : ℕ} (o : LocalOrientation) (c c' : Fin n → Silbot.Shape)
    (p p' : Fin n → Option Silbot.Decision) (j : Fin n) (x : Node)
    (hj1 : (c' j).head = (c j).head) (hj2 : (c' j).tail = some x)
    (hne : ∀ i, i ≠ j → c' i = c i) (hpne : ∀ i, i ≠ j → p' i = p i)
    (htl : (c j).tail = none) (hpd : p j = some (Silbot.Decision.toward x))
    (hgood : x = (c j).head + eDir o ∨ x = (c j).head + seDir o)
    (hc : cn_RC o (cn_cfg o c p)) : cn_RC o (cn_cfg o c' p') := by
  have hhead : ∀ i, (c' i).head = (c i).head := by
    intro i
    by_cases hij : i = j
    · rw [hij]
      exact hj1
    · rw [hne i hij]
  have hocc : ∀ y, Silbot.occupiedAt c' y ↔ Silbot.occupiedAt c y := by
    intro y
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨i, (hhead i).symm.trans hi⟩
    · rintro ⟨i, hi⟩
      exact ⟨i, (hhead i).trans hi⟩
  have htail1 : ∀ i y, (c' i).tail = some y → (c i).tail = some y ∨ y = x := by
    intro i y h1
    by_cases hij : i = j
    · rw [hij, hj2] at h1
      exact Or.inr (Option.some.inj h1).symm
    · rw [hne i hij] at h1
      exact Or.inl h1
  have htail2 : ∀ i y, (c i).tail = some y → (c' i).tail = some y := by
    intro i y h1
    have hij : i ≠ j := by
      intro hij
      rw [hij, htl] at h1
      cases h1
    rw [hne i hij]
    exact h1
  -- the support
  have hS2 : ∀ y, y ∈ (cn_cfg o c p).S → y ∈ (cn_cfg o c' p').S := by
    intro y hy
    refine (cn_mem_S o c' p' y).2 ?_
    rcases (cn_mem_S o c p y).1 hy with h1 | ⟨h1, i, hi⟩
    · exact Or.inl ((hocc y).2 h1)
    · exact Or.inr ⟨fun h2 => h1 ((hocc y).1 h2), i, htail2 i y hi⟩
  have hxS : x ∈ (cn_cfg o c' p').S := (cn_mem_S o c' p' x).2 (cn_tail_supp c' hj2)
  have hS1 : ∀ y, y ∈ (cn_cfg o c' p').S → y ∈ (cn_cfg o c p).S ∨ y = x := by
    intro y hy
    rcases (cn_mem_S o c' p' y).1 hy with h1 | ⟨-, i, hi⟩
    · exact Or.inl ((cn_mem_S o c p y).2 (Or.inl ((hocc y).1 h1)))
    · rcases htail1 i y hi with h2 | h2
      · exact Or.inl ((cn_mem_S o c p y).2 (cn_tail_supp c h2))
      · exact Or.inr h2
  -- the faller tops
  have hT : ∀ y, y ∈ (cn_cfg o c' p').T → y ∈ (cn_cfg o c p).T := by
    intro y hy
    obtain ⟨i, hi, h1⟩ := (cn_mem_T o c' p' y).1 hy
    refine (cn_mem_T o c p y).2 ⟨i, (hhead i).symm.trans hi, ?_⟩
    by_cases hij : i = j
    · rcases h1 with h1 | ⟨h1, -⟩
      · rw [hij, hj2] at h1
        rw [hij]
        refine Or.inr ⟨htl, ?_⟩
        rw [hpd, Option.some.inj h1]
      · rw [hij, hj2] at h1
        cases h1
    · rcases h1 with h1 | ⟨h1, h2⟩
      · rw [hne i hij] at h1
        exact Or.inl h1
      · rw [hne i hij] at h1
        rw [hpne i hij] at h2
        exact Or.inr ⟨h1, h2⟩
  -- the headless tails
  have hH : ∀ y, y ∈ (cn_cfg o c' p').H →
      y ∈ (cn_cfg o c p).H ∨ (y = x ∧ y ∉ (cn_cfg o c p).S) := by
    intro y hy
    obtain ⟨h1, i, hi⟩ := (cn_mem_H o c' p' y).1 hy
    have h2 : ¬ Silbot.occupiedAt c y := fun h3 => h1 ((hocc y).2 h3)
    rcases htail1 i y hi with h3 | h3
    · exact Or.inl ((cn_mem_H o c p y).2 ⟨h2, i, h3⟩)
    · by_cases h4 : y ∈ (cn_cfg o c p).S
      · rcases (cn_mem_S o c p y).1 h4 with h5 | h5
        · exact absurd h5 h2
        · exact Or.inl ((cn_mem_H o c p y).2 h5)
      · exact Or.inr ⟨h3, h4⟩
  have hjS : (c j).head ∈ (cn_cfg o c p).S :=
    (cn_mem_S o c p (c j).head).2 (Or.inl ⟨j, rfl⟩)
  have hjH : (c j).head ∉ (cn_cfg o c' p').H :=
    fun h1 => ((cn_mem_H o c' p' (c j).head).1 h1).1 ⟨j, hj1⟩
  by_cases hxS0 : x ∈ (cn_cfg o c p).S
  · -- the target was in the support already
    refine cn_RC_mono o (cn_cfg o c p) (cn_cfg o c' p') ?_ hS2 hT ?_ hc
    · intro y hy
      rcases hS1 y hy with h1 | h1
      · exact h1
      · rw [h1]
        exact hxS0
    · intro y hy
      rcases hH y hy with h1 | ⟨h1, h2⟩
      · exact h1
      · rw [h1] at h2
        exact absurd hxS0 h2
  · -- the target is a new node of the support
    have hcoord := cn_coord o (c j).head x
    have ht : (cn_u o x = cn_u o (c j).head + 1 ∧ cn_v o x = cn_v o (c j).head) ∨
        (cn_u o x = cn_u o (c j).head ∧ cn_v o x = cn_v o (c j).head - 1) := by
      rcases hgood with h1 | h1
      · exact Or.inl (hcoord.1 h1)
      · exact Or.inr (hcoord.2 h1)
    refine cn_RC_grow o (cn_cfg o c p) (cn_cfg o c' p') (c j).head x ht hjS hxS0 hS1 hS2 hxS hT
      ?_ ?_ hjH hc
    · intro h1
      obtain ⟨i, hi, -⟩ := (cn_mem_T o c p x).1 (hT x h1)
      exact hxS0 ((cn_mem_S o c p x).2 (Or.inl ⟨i, hi⟩))
    · intro y hy
      rcases hH y hy with h1 | ⟨h1, -⟩
      · exact Or.inl h1
      · exact Or.inr h1

/-- A move keeps the invariant. -/
private theorem cn_move {n : ℕ} (o : LocalOrientation) (c : Fin n → Silbot.Shape)
    (p : Fin n → Option Silbot.Decision) (hv : Silbot.Valid c) (j : Fin n)
    (a : Silbot.Decision) (hpj : p j = some a) (hgd : GoodDir o (c j))
    (hgp : GoodPending o (c j) (some a))
    (hpush : (c j).tail = some ((c j).head + eDir o) → ∃ k, (c k).tail = some (c j).head)
    (hc : cn_RC o (cn_cfg o c p)) :
    cn_RC o (cn_cfg o (Function.update c j (Silbot.moveShape c j a))
      (Function.update p j none)) := by
  have hpne : ∀ i, i ≠ j → Function.update p j none i = p i :=
    fun i hij => cn_upd_ne p j none hij
  have hpj' : Function.update p j none j = none := cn_upd_self p j none
  have hcne : ∀ i, i ≠ j → Function.update c j (Silbot.moveShape c j a) i = c i :=
    fun i hij => cn_upd_ne c j (Silbot.moveShape c j a) hij
  have hcj : Function.update c j (Silbot.moveShape c j a) j = Silbot.moveShape c j a :=
    cn_upd_self c j (Silbot.moveShape c j a)
  rcases cn_move_cases c j a with hm | ⟨w, htl, hw, hm⟩ | ⟨x, htl, ha, hm⟩
  · -- nothing moves
    rw [hm, Function.update_eq_self]
    refine cn_pend o c p (Function.update p j none) j hpne (fun h1 => ?_) hc
    rw [hpj'] at h1
    cases h1
  · -- a contraction
    have hgood : w = (c j).head + eDir o ∨ w = (c j).head + seDir o := by
      rcases hgd with h1 | h1 | h1
      · rw [htl] at h1
        cases h1
      · rw [htl] at h1
        exact Or.inl (Option.some.inj h1)
      · rw [htl] at h1
        exact Or.inr (Option.some.inj h1)
    refine cn_contract o c (Function.update c j (Silbot.moveShape c j a)) p
      (Function.update p j none) hv j w (congrArg Amp.head (hcj.trans hm))
      (congrArg Amp.tail (hcj.trans hm)) hcne hpj' hpne htl hw hgood (fun h1 => hpush ?_) hc
    rw [htl, h1]
  · -- an expansion
    have hgood : x = (c j).head + eDir o ∨ x = (c j).head + seDir o := by
      rw [ha] at hgp
      exact hgp
    rw [ha] at hpj
    have e0 : Function.update c j (Silbot.moveShape c j a) j = ⟨(c j).head, some x⟩ :=
      hcj.trans hm
    have e1 : (Function.update c j (Silbot.moveShape c j a) j).head = (c j).head := by
      rw [e0]
    have e2 : (Function.update c j (Silbot.moveShape c j a) j).tail = some x := by
      rw [e0]
    exact cn_expand o c (Function.update c j (Silbot.moveShape c j a)) p
      (Function.update p j none) j x e1 e2 hcne hpne htl hpj hgood hc

/-- One step of WRain keeps the invariant. -/
private theorem cn_step {n : ℕ} (o : LocalOrientation) (ors : Fin n → LocalOrientation)
    (hor : ∀ i, (ors i).toGlobal = o.toGlobal) (s : Silbot.State (Fin n))
    (hv : Silbot.Valid s.shape)
    (hg : ∀ i, GoodDir o (s.shape i) ∧ GoodPending o (s.shape i) (s.pending i))
    (hp : cn_Push o s) (e : Silbot.Event (Fin n))
    (hc : cn_RC o (cn_cfg o s.shape s.pending)) :
    cn_RC o (cn_cfg o (s.step wrain Silbot.lineReading.sensing ors e).shape
      (s.step wrain Silbot.lineReading.sensing ors e).pending) := by
  rcases cn_step_eq s ors e with ⟨hsh, hpe⟩ | ⟨j, -, hsh, hpe⟩ | ⟨j, a, hpj, hsh, hpe⟩
  · rw [hsh, hpe]
    exact hc
  · rw [hsh, hpe]
    exact cn_look o s.shape s.pending hv j (ors j) (hor j) hc
  · rw [hsh, hpe]
    refine cn_move o s.shape s.pending hv j a hpj (hg j).1 ?_ (fun h1 => hp j (Or.inl h1)) hc
    rw [← hpj]
    exact (hg j).2

/-- **The invariant along a run**: the support is connected through reliable king edges. -/
private theorem cn_run (w : MatterInstance) (hw : Start w) (r : Silbot.Run (Fin w.n))
    (o : LocalOrientation) (ho : Framed r o) (t : ℕ) :
    cn_RC o (cn_cfg o (st w r t).shape (st w r t).pending) := by
  induction t with
  | zero => exact cn_base o w hw
  | succ t ih =>
    exact cn_step o r.orient ho (st w r t)
      (Silbot.Run.valid r wrain Silbot.lineReading.sensing hw.2.2.1 t)
      (good_inv w hw.2.2.2 r o ho t) (cn_push_run w hw r o ho t) (r.ev t) ih

/-- **The support stays `Rel21`-connected** in every admitted run of WRain with a common frame. -/
theorem conn21_invariant (w : MatterInstance) (hw : Start w) (r : Silbot.Run (Fin w.n))
    (hr : Silbot.Admissible Silbot.lineReading wrain w r) (o : LocalOrientation)
    (ho : Framed r o) (t : ℕ) :
    Conn21 o (Silbot.support (shapes w r t)) := by
  have _hr := hr
  intro x hx y hy
  have h1 : Relation.ReflTransGen (cn_E o (cn_cfg o (st w r t).shape (st w r t).pending)) x y :=
    cn_run w hw r o ho t x hx y hy
  refine cn_lift0 ?_ h1
  rintro a b ⟨haS, hbS, hK, -, -⟩
  by_cases hab : a = b
  · exact cn_rtg_of_eq hab
  · exact Relation.ReflTransGen.single ⟨haS, hbS, cn_K_rel o hK hab⟩

end

end MobilityMatters.Survey.ShapeFormationAmoebots.SilbotLineWRain
