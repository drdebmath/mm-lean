module

public import MobilityMatters.Theorems.SilbotLesc.Defs
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Int.Interval

@[expose] public section

/-!
# LESC over SILBOT: the topological core of P1

Hub task #940 (leader-election-amoebots / silbot), split piece of #1987 "Exists" (task #1989).

[DAngelo2020Silent] Theorem 1, Property P1, proof pp. 207624-5 (Figures 3-5): in a deeply simply
connected configuration some contracted particle `p` has `G(N1(p))` connected and `|N1(p)| ≤ 3`
(a vertex of a leaf polygon of the "tree of polygons"); when `|N1(p)| = 3` with central neighbour
`q` and side neighbours `r`, `s`, either `|N1(r)| ≤ 2`, or `|N1(s)| ≤ 2`, or `|N1(q)| > 3`
(Figure 5).

* `exists_good_node` (proved): a good set `C` of contracted nodes (finite, nonempty, simply
  connected) that is not in `5` has a node whose contracted neighbours form an arc of one or two
  consecutive directions, or an arc of three consecutive directions whose side neighbour has at
  most two contracted neighbours or whose central neighbour has more than three.

`Exists.lean` (#1987) derives `exists_target` from it.

## The proof (an Euler count instead of the tree of polygons)

The paper's argument (the envelope is a tree of polygons; the interior angles of a leaf polygon
sum to `(m - 2)π`) needs planar topology. It is replaced by a combinatorial Euler count that uses
the hole-freeness only through the connectivity of the empty nodes of a box.

1. *Local term.* For a pattern `T` of occupied directions, `ecL T = 6 - 3|T| + 2·#{i : i, i+1 ∈ T}`.
   It is positive only for the empty pattern and single arcs of one, two or three directions
   (`ec_LocA`, a 64-pattern `decide`).
2. *Count* (`ec_count`): `∑_{p ∈ C} ecL (N(p)) = 6 (#min - #sad)`, where `min` = no neighbour in the
   directions 3, 4, 5 and `sad` = neighbours in 3 and 5, none in 4 (translation double counting).
3. *Box duality* (`ec_rsad_card`, `ec_rmin_card`): for a box `R` with `C` strictly inside and
   `D = R \ C`, the shift by `dirVec 1` maps `rsad(D)` onto `min(C)` and `rmin(D)` onto `sad(C)` plus
   the top-right corner of `R`.
4. *Graph bound* (`ec_dual`): the graph `ecH` on `D` (at each node the edge up, else the edges right
   and up-left, minus one edge below the lowest-leftmost node of `C`) is connected (no holes:
   `ec_connected`; the dropped edges are recovered in reverse sweep order, `ec_claim`; the removed
   edge by the path around the box, `ec_special`) and has at most `#D - #rmin + #rsad - 1` edges.
   Mathlib's `Connected.card_vert_le_card_edgeSet_add_one` gives `#rmin ≤ #rsad`, hence
   `∑ ecL ≥ 6`.
5. *Discharging* (`ec_discharge`): if no node were good, a three-arc node `f` (its centre `q` has
   degree three, so `N(q)` is the arc back to `f`) gives one unit to its counter-clockwise side, in
   whose pattern `{f, q}` is a maximal two-arc; every other node has `ecL + #(maximal two-arcs) ≤ 0`.
   So `∑ ecL ≤ 0`, a contradiction.

| Source | Lean | Status |
|---|---|---|
| [DAngelo2020Silent] Thm 1, P1, existence of a contracted particle with `G(N1(p))` connected, `|N1(p)| ≤ 3`, and the degree test of Fig. 5, pp. 207624-5 | `exists_good_node` | PROVED (combinatorial Euler count replaces the tree-of-polygons argument) |
| (helper) local classification of direction patterns | `ec_LocA`, `ec_LocB`, `ec_LocC` | PROVED |
| (helper) Euler count of a finite node set | `ec_count` | PROVED |
| (helper) box duality and graph bound | `ec_rsad_card`, `ec_rmin_card`, `ec_dual` | PROVED |
| (helper) discharging | `ec_discharge` | PROVED |
-/

namespace MobilityMatters.Survey.LeaderElectionAmoebots.SilbotLesc

open MobilityMatters MobilityMatters.Matter MobilityMatters.Assemble.Matter
open scoped Classical
noncomputable section

/-! ## Direction arithmetic -/

/-- Direction `0` steps one unit to the right: `dirVec 0 = (1, 0)`. -/
theorem ec_dv0 : dirVec 0 = (1, 0) := by decide
/-- Direction `1` steps one unit up: `dirVec 1 = (0, 1)`. -/
theorem ec_dv1 : dirVec 1 = (0, 1) := by decide
/-- Direction `2` steps one unit left and one unit up: `dirVec 2 = (-1, 1)`. -/
theorem ec_dv2 : dirVec 2 = (-1, 1) := by decide
/-- Direction `3` steps one unit to the left: `dirVec 3 = (-1, 0)`. -/
theorem ec_dv3 : dirVec 3 = (-1, 0) := by decide
/-- Direction `4` steps one unit down: `dirVec 4 = (0, -1)`. -/
theorem ec_dv4 : dirVec 4 = (0, -1) := by decide
/-- Direction `5` steps one unit right and one unit down: `dirVec 5 = (1, -1)`. -/
theorem ec_dv5 : dirVec 5 = (1, -1) := by decide

/-- Every direction in `ZMod 6` is one of the six literal directions `0, 1, 2, 3, 4, 5`. -/
theorem ec_six : ∀ d : ZMod 6, d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by decide
/-- No direction vector is the zero displacement: `dirVec d ≠ 0` for every direction `d`. -/
theorem ec_ne0 : ∀ d : ZMod 6, dirVec d ≠ 0 := by decide
/-- Every direction vector has both coordinates between `-1` and `1` inclusive. -/
theorem ec_bnd : ∀ d : ZMod 6,
    -1 ≤ (dirVec d).1 ∧ (dirVec d).1 ≤ 1 ∧ -1 ≤ (dirVec d).2 ∧ (dirVec d).2 ≤ 1 := by decide
/-- Directions `d + 1` and `d + 4` are opposite: their vectors cancel, so `dirVec (d + 1) + dirVec (d + 4) = 0`. -/
theorem ec_i14 : ∀ d : ZMod 6, dirVec (d + 1) + dirVec (d + 4) = 0 := by decide
/-- The vector in direction `d + 1`, followed by the vector in direction `d + 5`, lands in direction `d`: `dirVec (d + 1) + dirVec (d + 5) = dirVec d`. -/
theorem ec_i15 : ∀ d : ZMod 6, dirVec (d + 1) + dirVec (d + 5) = dirVec d := by decide
/-- The vector in direction `d + 1`, followed by the vector in direction `d + 3`, lands in direction `d + 2`: `dirVec (d + 1) + dirVec (d + 3) = dirVec (d + 2)`. -/
theorem ec_i13 : ∀ d : ZMod 6, dirVec (d + 1) + dirVec (d + 3) = dirVec (d + 2) := by decide
/-- For every direction `d`, the vectors in directions `d` and `d + 2` add to the vector in direction `d + 1`: `dirVec d + dirVec (d + 2) = dirVec (d + 1)`. -/
theorem ec_i02 : ∀ d : ZMod 6, dirVec d + dirVec (d + 2) = dirVec (d + 1) := by decide
/-- Directions `d` and `d + 3` are opposite: their vectors cancel, so `dirVec d + dirVec (d + 3) = 0`. -/
theorem ec_i03 : ∀ d : ZMod 6, dirVec d + dirVec (d + 3) = 0 := by decide
/-- The vector in direction `d`, followed by the vector in direction `d + 4`, lands in direction `d - 1`: `dirVec d + dirVec (d + 4) = dirVec (d - 1)`. -/
theorem ec_i04 : ∀ d : ZMod 6, dirVec d + dirVec (d + 4) = dirVec (d - 1) := by decide
/-- In `ZMod 6`, adding `1` to `d + 4` gives `d + 5`. -/
theorem ec_z45 : ∀ d : ZMod 6, d + 4 + 1 = d + 5 := by decide
/-- In `ZMod 6`, subtracting `1` from `d + 4` gives `d + 3`. -/
theorem ec_z43 : ∀ d : ZMod 6, d + 4 - 1 = d + 3 := by decide
/-- In `ZMod 6`, adding `2` to `d + 4` wraps around to `d`. -/
theorem ec_z42 : ∀ d : ZMod 6, d + 4 + 2 = d := by decide
/-- Direction `d + 2` lies outside the three consecutive directions `{d - 1, d, d + 1}`. -/
theorem ec_n2 : ∀ d : ZMod 6, d + 2 ∉ ({d - 1, d, d + 1} : Finset (ZMod 6)) := by decide
/-- Direction `d + 1` lies outside the three consecutive directions `{d + 2, d + 3, d + 4}`. -/
theorem ec_n1 : ∀ d : ZMod 6, d + 1 ∉ ({d + 2, d + 3, d + 4} : Finset (ZMod 6)) := by decide
/-- The three consecutive directions `{d + 2, d + 3, d + 4}` are pairwise distinct, so the finset has cardinality `3`. -/
theorem ec_card3 : ∀ d : ZMod 6, ({d + 2, d + 3, d + 4} : Finset (ZMod 6)).card = 3 := by decide

/-- The vector in direction `0`, followed by the vector in direction `2`, lands in direction `1`: `dirVec 0 + dirVec 2 = dirVec 1`. -/
theorem ec_v02 : dirVec 0 + dirVec 2 = dirVec 1 := by decide
/-- The vector in direction `2`, followed by the vector in direction `0`, lands in direction `1`: `dirVec 2 + dirVec 0 = dirVec 1`. -/
theorem ec_v20 : dirVec 2 + dirVec 0 = dirVec 1 := by decide
/-- Directions `3` and `0` are opposite: their vectors cancel, so `dirVec 3 + dirVec 0 = 0`. -/
theorem ec_v30 : dirVec 3 + dirVec 0 = 0 := by decide
/-- Directions `4` and `1` are opposite: the down vector followed by the up vector cancels, so `dirVec 4 + dirVec 1 = 0`. -/
theorem ec_v41 : dirVec 4 + dirVec 1 = 0 := by decide
/-- Directions `5` and `2` are opposite: the down-right vector followed by the up-left vector cancels, so `dirVec 5 + dirVec 2 = 0`. -/
theorem ec_v52 : dirVec 5 + dirVec 2 = 0 := by decide
/-- The vector in direction `1`, followed by the vector in direction `3`, lands in direction `2`: `dirVec 1 + dirVec 3 = dirVec 2`. -/
theorem ec_v13 : dirVec 1 + dirVec 3 = dirVec 2 := by decide
/-- Directions `1` and `4` are opposite: the up vector followed by the down vector cancels, so `dirVec 1 + dirVec 4 = 0`. -/
theorem ec_v14 : dirVec 1 + dirVec 4 = 0 := by decide
/-- The vector in direction `1`, followed by the vector in direction `5`, lands in direction `0`: `dirVec 1 + dirVec 5 = dirVec 0`. -/
theorem ec_v15 : dirVec 1 + dirVec 5 = dirVec 0 := by decide
/-- The vector in direction `4`, followed by the vector in direction `0`, lands in direction `5`: `dirVec 4 + dirVec 0 = dirVec 5`. -/
theorem ec_v40 : dirVec 4 + dirVec 0 = dirVec 5 := by decide
/-- The vector in direction `4`, followed by the vector in direction `2`, lands in direction `3`: `dirVec 4 + dirVec 2 = dirVec 3`. -/
theorem ec_v42 : dirVec 4 + dirVec 2 = dirVec 3 := by decide

/-- Stepping right from the integer pair `(z, y)` in direction `0` increments the first coordinate: `(z, y) + dirVec 0 = (z + 1, y)`, with no hypothesis on `z` or `y`. -/
theorem ec_e0 (z y : ℤ) : (z, y) + dirVec 0 = (z + 1, y) := by
  rw [ec_dv0]; exact Prod.ext rfl (add_zero y)
/-- Stepping up from the integer pair `(z, y)` in direction `1` increments the second coordinate: `(z, y) + dirVec 1 = (z, y + 1)`, with no hypothesis on `z` or `y`. -/
theorem ec_e1 (z y : ℤ) : (z, y) + dirVec 1 = (z, y + 1) := by
  rw [ec_dv1]; exact Prod.ext (add_zero z) rfl
/-- Stepping up-left from the integer pair `(z, y)` in direction `2` decrements the first coordinate and increments the second: `(z, y) + dirVec 2 = (z - 1, y + 1)`, with no hypothesis on `z` or `y`. -/
theorem ec_e2 (z y : ℤ) : (z, y) + dirVec 2 = (z - 1, y + 1) := by
  rw [ec_dv2]; exact Prod.ext (sub_eq_add_neg z 1).symm rfl
/-- Stepping down from the integer pair `(z, y)` in direction `4` decrements the second coordinate: `(z, y) + dirVec 4 = (z, y - 1)`, with no hypothesis on `z` or `y`. -/
theorem ec_e4 (z y : ℤ) : (z, y) + dirVec 4 = (z, y - 1) := by
  rw [ec_dv4]; exact Prod.ext (add_zero z) (sub_eq_add_neg y 1).symm

/-- For any node `p`, the node one step right in direction `0` has first coordinate `p.1 + 1` and the same second coordinate `p.2`; no hypothesis on `p` is needed. -/
theorem ec_c0 (p : Node) : (p + dirVec 0).1 = p.1 + 1 ∧ (p + dirVec 0).2 = p.2 := by
  obtain ⟨x, y⟩ := p; rw [ec_e0]; exact ⟨rfl, rfl⟩
/-- Stepping up from any node `p` in direction `1` keeps the first coordinate `p.1` and increments the second coordinate to `p.2 + 1`; no hypothesis on `p` is needed. -/
theorem ec_c1 (p : Node) : (p + dirVec 1).1 = p.1 ∧ (p + dirVec 1).2 = p.2 + 1 := by
  obtain ⟨x, y⟩ := p; rw [ec_e1]; exact ⟨rfl, rfl⟩
/-- Stepping up-left from any node `p` in direction `2` decrements the first coordinate to `p.1 - 1` and increments the second coordinate to `p.2 + 1`; no hypothesis on `p` is needed. -/
theorem ec_c2 (p : Node) : (p + dirVec 2).1 = p.1 - 1 ∧ (p + dirVec 2).2 = p.2 + 1 := by
  obtain ⟨x, y⟩ := p; rw [ec_e2]; exact ⟨rfl, rfl⟩
/-- Stepping down from any node `p` in direction `4` keeps the first coordinate `p.1` and decrements the second coordinate to `p.2 - 1`; no hypothesis on `p` is needed. -/
theorem ec_c4 (p : Node) : (p + dirVec 4).1 = p.1 ∧ (p + dirVec 4).2 = p.2 - 1 := by
  obtain ⟨x, y⟩ := p; rw [ec_e4]; exact ⟨rfl, rfl⟩

/-! ## Integer indicators and the local term -/

/-- The indicator of a proposition, as an integer. -/
def ec1 (P : Prop) [Decidable P] : ℤ := if P then 1 else 0

/-- If the decidable propositions `P` and `Q` are equivalent, then their integer indicators `ec1 P` and `ec1 Q` agree, since both are `1` when the proposition holds and `0` otherwise. -/
theorem ec1_congr {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) : ec1 P = ec1 Q := by
  unfold ec1
  by_cases hp : P
  · have hq : Q := h.1 hp
    simp [hp, hq]
  · have hq : ¬ Q := fun hq => hp (h.2 hq)
    simp [hp, hq]

/-- The cardinality of the filter of a finite set `s` by a decidable predicate `P`, cast to `ℤ`, equals the sum over `s` of the indicator `ec1 (P x)` of the predicate at each element. -/
theorem ec_card_filter_eq {α : Type*} (s : Finset α) (P : α → Prop) [DecidablePred P] :
    ((s.filter P).card : ℤ) = ∑ x ∈ s, ec1 (P x) := by
  exact Finset.natCast_card_filter P s

/-- A sum over all six directions `j : ZMod 6` of an integer-valued function `f` is the sum of its values at `0`, `1`, `2`, `3`, `4` and `5`, in that order. -/
theorem ec_sum6 (f : ZMod 6 → ℤ) : ∑ j, f j = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  have h : (Finset.univ : Finset (ZMod 6)) = {0, 1, 2, 3, 4, 5} := by decide
  rw [h, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert,
    Finset.sum_insert, Finset.sum_singleton]
  · ring
  all_goals decide

/-- The local Euler term of a pattern of occupied directions:
`6 - 3·(number of directions) + 2·(number of consecutive occupied pairs)`. -/
def ecL (T : Finset (ZMod 6)) : ℤ :=
  6 - 3 * (ec1 ((0 : ZMod 6) ∈ T) + ec1 ((1 : ZMod 6) ∈ T) + ec1 ((2 : ZMod 6) ∈ T) +
      ec1 ((3 : ZMod 6) ∈ T) + ec1 ((4 : ZMod 6) ∈ T) + ec1 ((5 : ZMod 6) ∈ T)) +
    2 * (ec1 ((0 : ZMod 6) ∈ T ∧ (1 : ZMod 6) ∈ T) + ec1 ((1 : ZMod 6) ∈ T ∧ (2 : ZMod 6) ∈ T) +
      ec1 ((2 : ZMod 6) ∈ T ∧ (3 : ZMod 6) ∈ T) + ec1 ((3 : ZMod 6) ∈ T ∧ (4 : ZMod 6) ∈ T) +
      ec1 ((4 : ZMod 6) ∈ T ∧ (5 : ZMod 6) ∈ T) + ec1 ((5 : ZMod 6) ∈ T ∧ (0 : ZMod 6) ∈ T))

/-- The number of maximal arcs of exactly two directions in a pattern (indexed by their first
direction). -/
def ecNu (T : Finset (ZMod 6)) : ℤ :=
  ((Finset.univ.filter (fun j : ZMod 6 => j ∈ T ∧ j + 1 ∈ T ∧ j - 1 ∉ T ∧ j + 2 ∉ T)).card : ℤ)

/-- **Local classification** (64 patterns): the local term plus the number of maximal two-arcs is
nonpositive unless the pattern is empty or a single arc of at most three directions. -/
theorem ec_LocA : ∀ T : Finset (ZMod 6), ecL T + ecNu T ≤ 0 ∨ T = ∅ ∨ (∃ d, T = {d}) ∨
    (∃ d, T = {d, d + 1}) ∨ ∃ d, T = {d - 1, d, d + 1} := by
  decide +kernel

/-- For every centre direction `d`, the local Euler term `ecL` of the three-direction arc `{d - 1, d, d + 1}` is `1`. -/
theorem ec_LocB : ∀ d : ZMod 6, ecL {d - 1, d, d + 1} = 1 := by
  decide +kernel

/-- In the three-direction arc `{e - 1, e, e + 1}`, if `j` lies in the arc and the next direction `j + 1` also lies in the arc, then either the previous direction `j - 1` lies in the arc or the direction two steps ahead, `j + 2`, lies in the arc. -/
theorem ec_LocC : ∀ e j : ZMod 6, j ∈ ({e - 1, e, e + 1} : Finset (ZMod 6)) →
    j + 1 ∈ ({e - 1, e, e + 1} : Finset (ZMod 6)) →
    j - 1 ∈ ({e - 1, e, e + 1} : Finset (ZMod 6)) ∨ j + 2 ∈ ({e - 1, e, e + 1} : Finset (ZMod 6)) := by
  decide +kernel

/-! ## Good nodes -/

/-- The conclusion of `exists_good_node` at a node `p`. -/
def ecGood (C : Set Node) (p : Node) : Prop :=
  (∃ d : ZMod 6, N1 C p = {p + dirVec d} ∨ N1 C p = {p + dirVec d, p + dirVec (d + 1)}) ∨
    ∃ d : ZMod 6, N1 C p = {p + dirVec (d - 1), p + dirVec d, p + dirVec (d + 1)} ∧
      (deg C (p + dirVec (d - 1)) ≤ 2 ∨ deg C (p + dirVec (d + 1)) ≤ 2 ∨ 3 < deg C (p + dirVec d))

/-- For a finite set `F` viewed as a set of nodes, direction `e` belongs to `vbT (↑F) x`, the set of directions from `x` toward occupied nodes, exactly when the neighbour `x + dirVec e` lies in `F`. -/
theorem ec_mem_vbT {F : Finset Node} {x : Node} {e : ZMod 6} :
    e ∈ vbT (↑F : Set Node) x ↔ x + dirVec e ∈ F := by
  simp [vbT]

/-- If the occupied directions of `p` in `C` form the singleton `{d}`, i.e. `vbT C p = {d}`, then `p` is good: its contracted neighbour set `N1 C p` is the single node `p + dirVec d`. -/
theorem ec_good1 {C : Set Node} {p : Node} {d : ZMod 6} (h : vbT C p = {d}) : ecGood C p :=
  Or.inl ⟨d, Or.inl (by rw [vb_N1_eq, h]; simp)⟩

/-- If the occupied directions of `p` in `C` form the two consecutive directions `{d, d + 1}`, then `p` is good: its contracted neighbour set `N1 C p` is the two nodes `p + dirVec d` and `p + dirVec (d + 1)`. -/
theorem ec_good2 {C : Set Node} {p : Node} {d : ZMod 6} (h : vbT C p = {d, d + 1}) :
    ecGood C p :=
  Or.inl ⟨d, Or.inr (by rw [vb_N1_eq, h]; simp [Set.image_insert_eq])⟩

/-- If the occupied directions of `p` in `C` form the three consecutive directions `{d - 1, d, d + 1}` and the central neighbour `p + dirVec d` has more than three neighbours in `C` (`3 < deg C (p + dirVec d)`), then `p` is good via the three-direction alternative, with the central-degree condition. -/
theorem ec_good3 {C : Set Node} {p : Node} {d : ZMod 6} (h : vbT C p = {d - 1, d, d + 1})
    (hq : 3 < deg C (p + dirVec d)) : ecGood C p :=
  Or.inr ⟨d, by rw [vb_N1_eq, h]; simp [Set.image_insert_eq], Or.inr (Or.inr hq)⟩

/-- If the occupied directions of `p` in `C` form the three consecutive directions `{d - 1, d, d + 1}` (hypothesis `h`) and `p` is not good (`hng : ¬ ecGood C p`), then the central neighbour `p + dirVec d` has degree at most `3` in `C`. This is the contrapositive of `ec_good3`: a central degree above `3` would make `p` good. -/
theorem ec_deg_center {C : Set Node} {p : Node} {d : ZMod 6} (h : vbT C p = {d - 1, d, d + 1})
    (hng : ¬ ecGood C p) : deg C (p + dirVec d) ≤ 3 :=
  not_lt.1 (fun hq => hng (ec_good3 h hq))

/-! ## The Euler count -/

/-- No neighbour in the directions `3, 4, 5` (a local minimum of the sweep). -/
def ecMin (F : Finset Node) (p : Node) : Prop :=
  p + dirVec 3 ∉ F ∧ p + dirVec 4 ∉ F ∧ p + dirVec 5 ∉ F

/-- Neighbours in the directions `3` and `5`, none in `4` (a saddle of the sweep). -/
def ecSad (F : Finset Node) (p : Node) : Prop :=
  p + dirVec 3 ∈ F ∧ p + dirVec 4 ∉ F ∧ p + dirVec 5 ∈ F

/-- Translation double counting for one shift. If `u` and `w` are opposite displacements (`huw : u + w = 0`), then over a finite set `F` the number of nodes `p` whose `u`-neighbour `p + u` lies in `F` equals the number of nodes `q` whose `w`-neighbour `q + w` lies in `F`: the map `p ↦ p + u` is a bijection between the two filtered sets, with inverse `q ↦ q + w`. -/
theorem ec_tr1 (F : Finset Node) (u w : Node) (huw : u + w = 0) :
    ∑ p ∈ F, ec1 (p + u ∈ F) = ∑ q ∈ F, ec1 (q + w ∈ F) := by
  have hc : (F.filter (fun p => p + u ∈ F)).card = (F.filter (fun q => q + w ∈ F)).card := by
    apply Finset.card_nbij' (fun p => p + u) (fun q => q + w)
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter] at hp ⊢
      exact ⟨hp.2, by rw [add_assoc, huw, add_zero]; exact hp.1⟩
    · intro q hq
      simp only [Finset.mem_coe, Finset.mem_filter] at hq ⊢
      exact ⟨hq.2, by rw [add_assoc, add_comm w u, huw, add_zero]; exact hq.1⟩
    · intro p _
      show p + u + w = p
      rw [add_assoc, huw, add_zero]
    · intro q _
      show q + w + u = q
      rw [add_assoc, add_comm w u, huw, add_zero]
  calc ∑ p ∈ F, ec1 (p + u ∈ F) = ((F.filter (fun p => p + u ∈ F)).card : ℤ) :=
        (ec_card_filter_eq F (fun p => p + u ∈ F)).symm
    _ = ((F.filter (fun q => q + w ∈ F)).card : ℤ) := by rw [hc]
    _ = ∑ q ∈ F, ec1 (q + w ∈ F) := ec_card_filter_eq F (fun q => q + w ∈ F)

/-- Translation double counting for a pair of shifts. Given `u + w = 0` and `w + u' = w'`, the number of nodes `p ∈ F` with both `p + u ∈ F` and `p + u' ∈ F` equals the number of nodes `q ∈ F` with both `q + w' ∈ F` and `q + w ∈ F`. As in `ec_tr1`, the map `p ↦ p + u` is a bijection between the two filtered sets, with inverse `q ↦ q + w`. -/
theorem ec_tr2 (F : Finset Node) (u u' w w' : Node) (huw : u + w = 0) (hw' : w + u' = w') :
    ∑ p ∈ F, ec1 (p + u ∈ F ∧ p + u' ∈ F) = ∑ q ∈ F, ec1 (q + w' ∈ F ∧ q + w ∈ F) := by
  have hc : (F.filter (fun p => p + u ∈ F ∧ p + u' ∈ F)).card =
      (F.filter (fun q => q + w' ∈ F ∧ q + w ∈ F)).card := by
    apply Finset.card_nbij' (fun p => p + u) (fun q => q + w)
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter] at hp ⊢
      refine ⟨hp.2.1, ?_, ?_⟩
      · have e : p + u + w' = p + u' := by
          rw [← hw', ← add_assoc, add_assoc p u w, huw, add_zero]
        rw [e]; exact hp.2.2
      · rw [add_assoc, huw, add_zero]; exact hp.1
    · intro q hq
      simp only [Finset.mem_coe, Finset.mem_filter] at hq ⊢
      refine ⟨hq.2.2, ?_, ?_⟩
      · rw [add_assoc, add_comm w u, huw, add_zero]; exact hq.1
      · rw [add_assoc, hw']; exact hq.2.1
    · intro p _
      show p + u + w = p
      rw [add_assoc, huw, add_zero]
    · intro q _
      show q + w + u = q
      rw [add_assoc, add_comm w u, huw, add_zero]
  calc ∑ p ∈ F, ec1 (p + u ∈ F ∧ p + u' ∈ F)
        = ((F.filter (fun p => p + u ∈ F ∧ p + u' ∈ F)).card : ℤ) :=
        (ec_card_filter_eq F (fun p => p + u ∈ F ∧ p + u' ∈ F)).symm
    _ = ((F.filter (fun q => q + w' ∈ F ∧ q + w ∈ F)).card : ℤ) := by rw [hc]
    _ = ∑ q ∈ F, ec1 (q + w' ∈ F ∧ q + w ∈ F) :=
        ec_card_filter_eq F (fun q => q + w' ∈ F ∧ q + w ∈ F)

set_option maxHeartbeats 800000 in
/-- **The Euler count**: the local terms of a finite node set sum to six times
`#min - #sad`. -/
theorem ec_count (F : Finset Node) :
    ∑ p ∈ F, ecL (vbT (↑F : Set Node) p) =
      6 * (((F.filter (ecMin F)).card : ℤ) - ((F.filter (ecSad F)).card : ℤ)) := by
  have hL : ∀ p, ecL (vbT (↑F : Set Node) p) =
      6 - 3 * (ec1 (p + dirVec 0 ∈ F) + ec1 (p + dirVec 1 ∈ F) + ec1 (p + dirVec 2 ∈ F) +
          ec1 (p + dirVec 3 ∈ F) + ec1 (p + dirVec 4 ∈ F) + ec1 (p + dirVec 5 ∈ F)) +
        2 * (ec1 (p + dirVec 0 ∈ F ∧ p + dirVec 1 ∈ F) + ec1 (p + dirVec 1 ∈ F ∧ p + dirVec 2 ∈ F) +
          ec1 (p + dirVec 2 ∈ F ∧ p + dirVec 3 ∈ F) + ec1 (p + dirVec 3 ∈ F ∧ p + dirVec 4 ∈ F) +
          ec1 (p + dirVec 4 ∈ F ∧ p + dirVec 5 ∈ F) + ec1 (p + dirVec 5 ∈ F ∧ p + dirVec 0 ∈ F)) := by
    intro p
    have hm : ∀ i : ZMod 6, i ∈ vbT (↑F : Set Node) p ↔ p + dirVec i ∈ F := fun i => ec_mem_vbT
    unfold ecL
    rw [ec1_congr (hm 0), ec1_congr (hm 1), ec1_congr (hm 2), ec1_congr (hm 3), ec1_congr (hm 4),
      ec1_congr (hm 5), ec1_congr (and_congr (hm 0) (hm 1)), ec1_congr (and_congr (hm 1) (hm 2)),
      ec1_congr (and_congr (hm 2) (hm 3)), ec1_congr (and_congr (hm 3) (hm 4)),
      ec1_congr (and_congr (hm 4) (hm 5)), ec1_congr (and_congr (hm 5) (hm 0))]
  have hms : ∀ p, ec1 (ecMin F p) - ec1 (ecSad F p) =
      1 - ec1 (p + dirVec 3 ∈ F) - ec1 (p + dirVec 4 ∈ F) - ec1 (p + dirVec 5 ∈ F) +
        ec1 (p + dirVec 3 ∈ F ∧ p + dirVec 4 ∈ F) + ec1 (p + dirVec 4 ∈ F ∧ p + dirVec 5 ∈ F) := by
    intro p
    by_cases h3 : p + dirVec 3 ∈ F <;> by_cases h4 : p + dirVec 4 ∈ F <;>
      by_cases h5 : p + dirVec 5 ∈ F <;> simp [ec1, ecMin, ecSad, h3, h4, h5]
  have E1 : ∑ p ∈ F, ecL (vbT (↑F : Set Node) p) = 6 * (F.card : ℤ) -
      3 * (∑ p ∈ F, ec1 (p + dirVec 0 ∈ F) + ∑ p ∈ F, ec1 (p + dirVec 1 ∈ F) +
        ∑ p ∈ F, ec1 (p + dirVec 2 ∈ F) + ∑ p ∈ F, ec1 (p + dirVec 3 ∈ F) +
        ∑ p ∈ F, ec1 (p + dirVec 4 ∈ F) + ∑ p ∈ F, ec1 (p + dirVec 5 ∈ F)) +
      2 * (∑ p ∈ F, ec1 (p + dirVec 0 ∈ F ∧ p + dirVec 1 ∈ F) +
        ∑ p ∈ F, ec1 (p + dirVec 1 ∈ F ∧ p + dirVec 2 ∈ F) +
        ∑ p ∈ F, ec1 (p + dirVec 2 ∈ F ∧ p + dirVec 3 ∈ F) +
        ∑ p ∈ F, ec1 (p + dirVec 3 ∈ F ∧ p + dirVec 4 ∈ F) +
        ∑ p ∈ F, ec1 (p + dirVec 4 ∈ F ∧ p + dirVec 5 ∈ F) +
        ∑ p ∈ F, ec1 (p + dirVec 5 ∈ F ∧ p + dirVec 0 ∈ F)) := by
    rw [Finset.sum_congr rfl (fun p _ => hL p)]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      nsmul_eq_mul]
    try ring
  have E2 : ((F.filter (ecMin F)).card : ℤ) - ((F.filter (ecSad F)).card : ℤ) =
      (F.card : ℤ) - ∑ p ∈ F, ec1 (p + dirVec 3 ∈ F) - ∑ p ∈ F, ec1 (p + dirVec 4 ∈ F) -
        ∑ p ∈ F, ec1 (p + dirVec 5 ∈ F) + ∑ p ∈ F, ec1 (p + dirVec 3 ∈ F ∧ p + dirVec 4 ∈ F) +
        ∑ p ∈ F, ec1 (p + dirVec 4 ∈ F ∧ p + dirVec 5 ∈ F) := by
    rw [ec_card_filter_eq F (ecMin F), ec_card_filter_eq F (ecSad F), ← Finset.sum_sub_distrib,
      Finset.sum_congr rfl (fun p _ => hms p)]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      mul_one]
    try ring
  have t1 := ec_tr1 F (dirVec 0) (dirVec 3) (by decide)
  have t2 := ec_tr1 F (dirVec 1) (dirVec 4) (by decide)
  have t3 := ec_tr1 F (dirVec 2) (dirVec 5) (by decide)
  have t4 := ec_tr2 F (dirVec 0) (dirVec 1) (dirVec 3) (dirVec 2) (by decide) (by decide)
  have t5 := ec_tr2 F (dirVec 2) (dirVec 3) (dirVec 5) (dirVec 4) (by decide) (by decide)
  have t6 := ec_tr2 F (dirVec 1) (dirVec 2) (dirVec 4) (dirVec 3) (by decide) (by decide)
  have t7 := ec_tr2 F (dirVec 3) (dirVec 4) (dirVec 0) (dirVec 5) (by decide) (by decide)
  linarith

/-! ## The box and its duality with the sweep -/

/-- The box `[a, a'] × [b, b']`. -/
def ecBox (a a' b b' : ℤ) : Finset Node := Finset.Icc a a' ×ˢ Finset.Icc b b'

/-- Membership in the box `ecBox a a' b b' = (Finset.Icc a a') ×ˢ (Finset.Icc b b')` is coordinatewise: `q` lies in the box exactly when `a ≤ q.1`, `q.1 ≤ a'`, `b ≤ q.2` and `q.2 ≤ b'`. -/
theorem ec_mem_box {a a' b b' : ℤ} {q : Node} :
    q ∈ ecBox a a' b b' ↔ a ≤ q.1 ∧ q.1 ≤ a' ∧ b ≤ q.2 ∧ q.2 ≤ b' := by
  simp only [ecBox, Finset.mem_product, Finset.mem_Icc, and_assoc]

/-- A neighbour of a strictly interior node stays in the closed box. If every node of `F` lies strictly inside the box (`hin`: `a < p.1 < a'` and `b < p.2 < b'` for all `p ∈ F`), then for `p ∈ F` and any direction `i`, the neighbour `p + dirVec i` lies in `ecBox a a' b b'`, since each coordinate of `dirVec i` is between `-1` and `1` (`ec_bnd`). -/
theorem ec_nbr {F : Finset Node} {a a' b b' : ℤ}
    (hin : ∀ p ∈ F, a < p.1 ∧ p.1 < a' ∧ b < p.2 ∧ p.2 < b') {p : Node} (hp : p ∈ F)
    (i : ZMod 6) : p + dirVec i ∈ ecBox a a' b b' := by
  have h := hin p hp
  have hb := ec_bnd i
  rw [ec_mem_box, Prod.fst_add, Prod.snd_add]
  omega

/-- No empty neighbour of the box complement in the directions `0, 1, 2` (reverse sweep). -/
def ecRmin (D : Finset Node) (q : Node) : Prop :=
  q + dirVec 0 ∉ D ∧ q + dirVec 1 ∉ D ∧ q + dirVec 2 ∉ D

/-- Reverse-sweep saddle of the box complement. -/
def ecRsad (D : Finset Node) (q : Node) : Prop :=
  q + dirVec 0 ∈ D ∧ q + dirVec 1 ∉ D ∧ q + dirVec 2 ∈ D

/-- Box duality between reverse saddles and minima. If `F` lies strictly inside the box (`hin`), the number of nodes of the complement `D = ecBox a a' b b' \ F` that are reverse-saddles (`ecRsad D`: neighbours in directions `0` and `2` in `D`, direction `1` not) equals the number of nodes of `F` that are minima (`ecMin F`: no neighbours in directions `3`, `4`, `5`). The shift `q ↦ q + dirVec 1` (up) gives a bijection between the two filtered sets. -/
theorem ec_rsad_card (F : Finset Node) (a a' b b' : ℤ)
    (hin : ∀ p ∈ F, a < p.1 ∧ p.1 < a' ∧ b < p.2 ∧ p.2 < b') :
    ((ecBox a a' b b' \ F).filter (ecRsad (ecBox a a' b b' \ F))).card =
      (F.filter (ecMin F)).card := by
  apply Finset.card_nbij' (fun q => q + dirVec 1) (fun p => p + dirVec 4)
  · intro q hq
    simp only [Finset.mem_coe, Finset.mem_filter, ecRsad, ecMin, Finset.mem_sdiff] at hq ⊢
    obtain ⟨⟨hqB, hqF⟩, ⟨h0B, h0F⟩, h1, ⟨h2B, h2F⟩⟩ := hq
    have h1F : q + dirVec 1 ∈ F := by
      by_contra hn
      have hnB : q + dirVec 1 ∉ ecBox a a' b b' := fun hB => h1 ⟨hB, hn⟩
      rw [ec_mem_box] at hqB h2B hnB
      have c1 := ec_c1 q
      have c2 := ec_c2 q
      omega
    refine ⟨h1F, ?_, ?_, ?_⟩
    · rw [add_assoc, ec_v13]; exact h2F
    · rw [add_assoc, ec_v14, add_zero]; exact hqF
    · rw [add_assoc, ec_v15]; exact h0F
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter, ecRsad, ecMin, Finset.mem_sdiff] at hp ⊢
    obtain ⟨hpF, h3, h4, h5⟩ := hp
    rw [add_assoc p (dirVec 4) (dirVec 0), add_assoc p (dirVec 4) (dirVec 1),
      add_assoc p (dirVec 4) (dirVec 2), ec_v40, ec_v41, ec_v42, add_zero]
    exact ⟨⟨ec_nbr hin hpF 4, h4⟩, ⟨ec_nbr hin hpF 5, h5⟩, fun h => h.2 hpF, ⟨ec_nbr hin hpF 3, h3⟩⟩
  · intro q _
    show q + dirVec 1 + dirVec 4 = q
    rw [add_assoc, ec_v14, add_zero]
  · intro p _
    show p + dirVec 4 + dirVec 1 = p
    rw [add_assoc, ec_v41, add_zero]

/-- Box duality between reverse minima and saddles, with one extra corner. If `a ≤ a'`, `b ≤ b'` and `F` lies strictly inside the box (`hin`), then the number of reverse-minima of the complement `D = ecBox a a' b b' \ F` (`ecRmin D`: no neighbours in directions `0`, `1`, `2`) equals the number of saddles of `F` (`ecSad F`: neighbours in directions `3` and `5`, none in `4`) plus one. The extra one is the top-right corner `(a', b')`, whose `0`, `1` and `2` neighbours leave the box; the remaining reverse-minima biject with the saddles of `F` by the shift `q ↦ q + dirVec 1`. -/
theorem ec_rmin_card (F : Finset Node) (a a' b b' : ℤ) (hab : a ≤ a') (hbb : b ≤ b')
    (hin : ∀ p ∈ F, a < p.1 ∧ p.1 < a' ∧ b < p.2 ∧ p.2 < b') :
    ((ecBox a a' b b' \ F).filter (ecRmin (ecBox a a' b b' \ F))).card =
      (F.filter (ecSad F)).card + 1 := by
  have hc : ((a', b') : Node) ∈ (ecBox a a' b b' \ F).filter (ecRmin (ecBox a a' b b' \ F)) := by
    simp only [Finset.mem_filter, Finset.mem_sdiff, ecRmin]
    refine ⟨⟨ec_mem_box.2 ⟨hab, le_rfl, hbb, le_rfl⟩, fun hF => ?_⟩, ?_, ?_, ?_⟩
    · have : a' < a' := (hin _ hF).2.1
      exact lt_irrefl _ this
    · rw [ec_e0, ec_mem_box]
      intro h
      have : a' + 1 ≤ a' := h.1.2.1
      omega
    · rw [ec_e1, ec_mem_box]
      intro h
      have : b' + 1 ≤ b' := h.1.2.2.2
      omega
    · rw [ec_e2, ec_mem_box]
      intro h
      have : b' + 1 ≤ b' := h.1.2.2.2
      omega
  rw [← Finset.card_erase_add_one hc]
  congr 1
  apply Finset.card_nbij' (fun q => q + dirVec 1) (fun p => p + dirVec 4)
  · intro q hq
    simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_filter, ecRmin, ecSad,
      Finset.mem_sdiff] at hq ⊢
    obtain ⟨hne, ⟨hqB, hqF⟩, h0, h1, h2⟩ := hq
    have h1F : q + dirVec 1 ∈ F := by
      by_contra hn
      have hnB : q + dirVec 1 ∉ ecBox a a' b b' := fun hB => h1 ⟨hB, hn⟩
      have c0 := ec_c0 q
      have c1 := ec_c1 q
      have h0F : q + dirVec 0 ∉ F := by
        intro hF
        have h' := hin _ hF
        rw [ec_mem_box] at hqB hnB
        omega
      have h0B : q + dirVec 0 ∉ ecBox a a' b b' := fun hB => h0 ⟨hB, h0F⟩
      rw [ec_mem_box] at hqB hnB h0B
      exact hne (Prod.ext (show q.1 = a' by omega) (show q.2 = b' by omega))
    refine ⟨h1F, ?_, ?_, ?_⟩
    · rw [add_assoc, ec_v13]
      by_contra hn
      have hB := ec_nbr hin h1F 3
      rw [add_assoc, ec_v13] at hB
      exact h2 ⟨hB, hn⟩
    · rw [add_assoc, ec_v14, add_zero]; exact hqF
    · rw [add_assoc, ec_v15]
      by_contra hn
      have hB := ec_nbr hin h1F 5
      rw [add_assoc, ec_v15] at hB
      exact h0 ⟨hB, hn⟩
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_filter, ecRmin, ecSad,
      Finset.mem_sdiff] at hp ⊢
    obtain ⟨hpF, h3, h4, h5⟩ := hp
    rw [add_assoc p (dirVec 4) (dirVec 0), add_assoc p (dirVec 4) (dirVec 1),
      add_assoc p (dirVec 4) (dirVec 2), ec_v40, ec_v41, ec_v42, add_zero]
    refine ⟨?_, ⟨ec_nbr hin hpF 4, h4⟩, fun h => h.2 h5, fun h => h.2 hpF, fun h => h.2 h3⟩
    intro h
    have hp' := hin p hpF
    have c4 := ec_c4 p
    rw [h] at c4
    have : b' = p.2 - 1 := c4.2
    omega
  · intro q _
    show q + dirVec 1 + dirVec 4 = q
    rw [add_assoc, ec_v14, add_zero]
  · intro p _
    show p + dirVec 4 + dirVec 1 = p
    rw [add_assoc, ec_v41, add_zero]

/-! ## The graph on the box complement -/

/-- The edges kept at `p` in the reverse sweep: up if possible, else right and up-left. -/
def ecKept (D : Finset Node) (p : Node) (j : ZMod 6) : Prop :=
  (j = 1 ∧ p + dirVec 1 ∈ D) ∨ (j = 0 ∧ p + dirVec 0 ∈ D ∧ p + dirVec 1 ∉ D) ∨
    (j = 2 ∧ p + dirVec 2 ∈ D ∧ p + dirVec 1 ∉ D)

/-- The kept edges, minus the up-left edge at `qs`. -/
def ecH (D : Finset Node) (qs : Node) : SimpleGraph {x // x ∈ D} :=
  SimpleGraph.fromRel fun x y => ∃ j, y.1 = x.1 + dirVec j ∧ ecKept D x.1 j ∧ ¬ (x.1 = qs ∧ j = 2)

/-- Reachability in `ecH` between nodes of `D`. -/
def ecRch (D : Finset Node) (qs u w : Node) : Prop :=
  ∃ (hu : u ∈ D) (hw : w ∈ D), (ecH D qs).Reachable ⟨u, hu⟩ ⟨w, hw⟩

/-- Reachability in the graph `ecH D qs` is reflexive: any node `u ∈ D` reaches itself (`ecRch D qs u u`), regardless of the special node `qs` whose up-left edge is dropped. -/
theorem ec_rch_refl {D : Finset Node} {qs u : Node} (hu : u ∈ D) : ecRch D qs u u :=
  ⟨hu, hu, SimpleGraph.Reachable.refl _⟩

/-- Reachability in `ecH D qs` is symmetric: if `u` reaches `w` in the graph on the complement `D` (with the up-left edge at `qs` removed), then `w` reaches `u`, for the same `D` and `qs`. -/
theorem ec_rch_symm {D : Finset Node} {qs u w : Node} (h : ecRch D qs u w) : ecRch D qs w u := by
  obtain ⟨hu, hw, hr⟩ := h
  exact ⟨hw, hu, hr.symm⟩

/-- Reachability in `ecH D qs` is transitive: if `u` reaches `v` and `v` reaches `w` (both in the same complement `D`, with the same special node `qs`), then `u` reaches `w`. -/
theorem ec_rch_trans {D : Finset Node} {qs u v w : Node} (h1 : ecRch D qs u v)
    (h2 : ecRch D qs v w) : ecRch D qs u w := by
  obtain ⟨hu, hv, r1⟩ := h1
  obtain ⟨hv', hw, r2⟩ := h2
  exact ⟨hu, hw, r1.trans r2⟩

/-- Adjacency in `ecH D qs` from a kept edge. For nodes `u w` of the subtype `{x // x ∈ D}`, if `w.1` is the `j`-neighbour of `u.1` (`hw : w.1 = u.1 + dirVec j`), the edge `j` is kept at `u.1` (`hk : ecKept D u.1 j`), and it is not the dropped up-left edge at the special node (`hs : ¬ (u.1 = qs ∧ j = 2)`), then `u` and `w` are adjacent in `ecH D qs`, by definition of that graph. -/
theorem ec_adj_of {D : Finset Node} {qs : Node} {u w : {x // x ∈ D}} {j : ZMod 6}
    (hw : w.1 = u.1 + dirVec j) (hk : ecKept D u.1 j) (hs : ¬ (u.1 = qs ∧ j = 2)) :
    (ecH D qs).Adj u w := by
  rw [ecH, SimpleGraph.fromRel_adj]
  refine ⟨fun h => ec_ne0 j ?_, Or.inl ⟨j, hw, hk, hs⟩⟩
  have h' : u.1 = w.1 := congrArg Subtype.val h
  rw [hw] at h'
  exact add_left_cancel (h'.symm.trans (add_zero u.1).symm)

/-- One kept step gives reachability. If `p ∈ D`, its `j`-neighbour `p + dirVec j` also lies in `D`, the edge `j` is kept at `p` (`hk : ecKept D p j`), and it is not the dropped up-left edge at `qs` (`hs : ¬ (p = qs ∧ j = 2)`), then `p` reaches `p + dirVec j` in `ecH D qs` (`ecRch D qs p (p + dirVec j)`), via the adjacency `ec_adj_of`. -/
theorem ec_rch_adj {D : Finset Node} {qs p : Node} {j : ZMod 6} (hp : p ∈ D)
    (hpj : p + dirVec j ∈ D) (hk : ecKept D p j) (hs : ¬ (p = qs ∧ j = 2)) :
    ecRch D qs p (p + dirVec j) :=
  ⟨hp, hpj, (ec_adj_of (u := ⟨p, hp⟩) (w := ⟨p + dirVec j, hpj⟩) rfl hk hs).reachable⟩

theorem ec_row {D : Finset Node} {qs : Node} {x x' y : ℤ} (hle : x ≤ x') (hx : (x, y) ∈ D)
    (hstep : ∀ z, x ≤ z → z < x' → ecRch D qs (z, y) (z + 1, y)) :
    ecRch D qs (x, y) (x', y) := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, x' = x + n :=
    ⟨(x' - x).toNat, by rw [Int.toNat_of_nonneg (show 0 ≤ x' - x by omega)]; ring⟩
  subst hn
  clear hle
  induction n with
  | zero => simpa using ec_rch_refl (qs := qs) hx
  | succ k ih =>
    have h1 := ih (fun z hz1 hz2 => hstep z hz1 (by omega))
    have h2 := hstep (x + k) (by omega) (by omega)
    have e : x + ((k + 1 : ℕ) : ℤ) = x + k + 1 := by push_cast; ring
    rw [e]
    exact ec_rch_trans h1 h2

theorem ec_col {D : Finset Node} {qs : Node} {x y y' : ℤ} (hle : y ≤ y') (hy : (x, y) ∈ D)
    (hstep : ∀ z, y ≤ z → z < y' → ecRch D qs (x, z) (x, z + 1)) :
    ecRch D qs (x, y) (x, y') := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, y' = y + n :=
    ⟨(y' - y).toNat, by rw [Int.toNat_of_nonneg (show 0 ≤ y' - y by omega)]; ring⟩
  subst hn
  clear hle
  induction n with
  | zero => simpa using ec_rch_refl (qs := qs) hy
  | succ k ih =>
    have h1 := ih (fun z hz1 hz2 => hstep z hz1 (by omega))
    have h2 := hstep (y + k) (by omega) (by omega)
    have e : y + ((k + 1 : ℕ) : ℤ) = y + k + 1 := by push_cast; ring
    rw [e]
    exact ec_rch_trans h1 h2

theorem ec_memD {F D : Finset Node} {a a' b b' : ℤ}
    (hD : ∀ q, q ∈ D ↔ (a ≤ q.1 ∧ q.1 ≤ a' ∧ b ≤ q.2 ∧ q.2 ≤ b') ∧ q ∉ F) {x y : ℤ}
    (h1 : a ≤ x) (h2 : x ≤ a') (h3 : b ≤ y) (h4 : y ≤ b') (h5 : (x, y) ∉ F) : (x, y) ∈ D :=
  (hD _).2 ⟨⟨h1, h2, h3, h4⟩, h5⟩

set_option maxHeartbeats 1600000 in
/-- The removed edge at `qs = (x0, y0 - 1)` is recovered by the path around the box, through
earlier nodes of the reverse sweep. -/
theorem ec_special {F D : Finset Node} {a a' b b' x0 y0 : ℤ}
    (hD : ∀ q, q ∈ D ↔ (a ≤ q.1 ∧ q.1 ≤ a' ∧ b ≤ q.2 ∧ q.2 ≤ b') ∧ q ∉ F)
    (hin : ∀ p ∈ F, a < p.1 ∧ p.1 < a' ∧ b < p.2 ∧ p.2 < b')
    (h0 : (x0, y0) ∈ F) (hy0 : ∀ p ∈ F, y0 ≤ p.2) (hx0 : ∀ p ∈ F, p.2 = y0 → x0 ≤ p.1)
    (IH : ∀ z ∈ D, (y0 - 1 < z.2 ∨ (z.2 = y0 - 1 ∧ x0 < z.1)) → ∀ j' : ZMod 6,
      (j' = 0 ∨ j' = 1) → z + dirVec j' ∈ D → ecRch D (x0, y0 - 1) z (z + dirVec j')) :
    ecRch D (x0, y0 - 1) (x0 + 1, y0 - 1) (x0 - 1, y0) := by
  have hb0 : a < x0 ∧ x0 < a' ∧ b < y0 ∧ y0 < b' := hin _ h0
  have nFlow : ∀ x y : ℤ, y < y0 → (x, y) ∉ F := fun x y h hF => by
    have : y0 ≤ y := hy0 _ hF
    omega
  have nFright : ∀ x y : ℤ, a' ≤ x → (x, y) ∉ F := fun x y h hF => by
    have : x < a' := (hin _ hF).2.1
    omega
  have nFleft : ∀ x y : ℤ, x ≤ a → (x, y) ∉ F := fun x y h hF => by
    have : a < x := (hin _ hF).1
    omega
  have nFtop : ∀ x y : ℤ, b' ≤ y → (x, y) ∉ F := fun x y h hF => by
    have : y < b' := (hin _ hF).2.2.2
    omega
  have nFrow : ∀ x : ℤ, x < x0 → (x, y0) ∉ F := fun x h hF => by
    have : x0 ≤ x := hx0 _ hF rfl
    omega
  have stR : ∀ z y : ℤ, (y0 - 1 < y ∨ (y = y0 - 1 ∧ x0 < z)) → (z, y) ∈ D → (z + 1, y) ∈ D →
      ecRch D (x0, y0 - 1) (z, y) (z + 1, y) := by
    intro z y hlt hz hz1
    have h := IH (z, y) hz hlt 0 (Or.inl rfl) (by rw [ec_e0]; exact hz1)
    rwa [ec_e0] at h
  have stC : ∀ x z : ℤ, (y0 - 1 < z ∨ (z = y0 - 1 ∧ x0 < x)) → (x, z) ∈ D → (x, z + 1) ∈ D →
      ecRch D (x0, y0 - 1) (x, z) (x, z + 1) := by
    intro x z hlt hz hz1
    have h := IH (x, z) hz hlt 1 (Or.inr rfl) (by rw [ec_e1]; exact hz1)
    rwa [ec_e1] at h
  have P1 : ecRch D (x0, y0 - 1) (x0 + 1, y0 - 1) (a', y0 - 1) :=
    ec_row (by omega)
      (ec_memD hD (by omega) (by omega) (by omega) (by omega) (nFlow _ _ (by omega)))
      (fun z hz1 hz2 => stR z (y0 - 1) (Or.inr ⟨rfl, by omega⟩)
        (ec_memD hD (by omega) (by omega) (by omega) (by omega) (nFlow _ _ (by omega)))
        (ec_memD hD (by omega) (by omega) (by omega) (by omega) (nFlow _ _ (by omega))))
  have P2 : ecRch D (x0, y0 - 1) (a', y0 - 1) (a', b') :=
    ec_col (by omega)
      (ec_memD hD (by omega) le_rfl (by omega) (by omega) (nFright _ _ le_rfl))
      (fun z hz1 hz2 => stC a' z (by omega)
        (ec_memD hD (by omega) le_rfl (by omega) (by omega) (nFright _ _ le_rfl))
        (ec_memD hD (by omega) le_rfl (by omega) (by omega) (nFright _ _ le_rfl)))
  have P3 : ecRch D (x0, y0 - 1) (a, b') (a', b') :=
    ec_row (by omega)
      (ec_memD hD le_rfl (by omega) (by omega) le_rfl (nFtop _ _ le_rfl))
      (fun z hz1 hz2 => stR z b' (Or.inl (by omega))
        (ec_memD hD (by omega) (by omega) (by omega) le_rfl (nFtop _ _ le_rfl))
        (ec_memD hD (by omega) (by omega) (by omega) le_rfl (nFtop _ _ le_rfl)))
  have P4 : ecRch D (x0, y0 - 1) (a, y0) (a, b') :=
    ec_col (by omega)
      (ec_memD hD le_rfl (by omega) (by omega) (by omega) (nFleft _ _ le_rfl))
      (fun z hz1 hz2 => stC a z (Or.inl (by omega))
        (ec_memD hD le_rfl (by omega) (by omega) (by omega) (nFleft _ _ le_rfl))
        (ec_memD hD le_rfl (by omega) (by omega) (by omega) (nFleft _ _ le_rfl)))
  have P5 : ecRch D (x0, y0 - 1) (a, y0) (x0 - 1, y0) :=
    ec_row (by omega)
      (ec_memD hD le_rfl (by omega) (by omega) (by omega) (nFrow _ (by omega)))
      (fun z hz1 hz2 => stR z y0 (Or.inl (by omega))
        (ec_memD hD (by omega) (by omega) (by omega) (by omega) (nFrow _ (by omega)))
        (ec_memD hD (by omega) (by omega) (by omega) (by omega) (nFrow _ (by omega))))
  exact ec_rch_trans P1 (ec_rch_trans P2 (ec_rch_trans (ec_rch_symm P3)
    (ec_rch_trans (ec_rch_symm P4) P5)))

set_option maxHeartbeats 1600000 in
/-- Every kept-or-dropped edge `{p, p + dirVec j}` (`j = 0, 1, 2`) of `D` is recovered in `ecH`,
by induction in the reverse sweep order (rows from the top, then columns from the right). -/
theorem ec_claim {F D : Finset Node} {a a' b b' x0 y0 : ℤ}
    (hD : ∀ q, q ∈ D ↔ (a ≤ q.1 ∧ q.1 ≤ a' ∧ b ≤ q.2 ∧ q.2 ≤ b') ∧ q ∉ F)
    (hin : ∀ p ∈ F, a < p.1 ∧ p.1 < a' ∧ b < p.2 ∧ p.2 < b')
    (h0 : (x0, y0) ∈ F) (hy0 : ∀ p ∈ F, y0 ≤ p.2) (hx0 : ∀ p ∈ F, p.2 = y0 → x0 ≤ p.1) :
    ∀ p ∈ D, ∀ j : ZMod 6, (j = 0 ∨ j = 1 ∨ j = 2) → p + dirVec j ∈ D →
      ecRch D (x0, y0 - 1) p (p + dirVec j) := by
  suffices H : ∀ r c : ℕ, ∀ p ∈ D, b' - p.2 = r → a' - p.1 = c → ∀ j : ZMod 6,
      (j = 0 ∨ j = 1 ∨ j = 2) → p + dirVec j ∈ D → ecRch D (x0, y0 - 1) p (p + dirVec j) by
    intro p hp
    have hpb := ((hD p).1 hp).1
    exact H _ _ p hp (Int.toNat_of_nonneg (by omega)).symm (Int.toNat_of_nonneg (by omega)).symm
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ihr =>
    intro c
    induction c using Nat.strong_induction_on with
    | _ c ihc =>
      intro p hp hr hc j hj hpj
      have IH : ∀ z ∈ D, (p.2 < z.2 ∨ (z.2 = p.2 ∧ p.1 < z.1)) → ∀ j' : ZMod 6,
          (j' = 0 ∨ j' = 1 ∨ j' = 2) → z + dirVec j' ∈ D →
            ecRch D (x0, y0 - 1) z (z + dirVec j') := by
        intro z hz hlt
        have hzb := ((hD z).1 hz).1
        have e1 := Int.toNat_of_nonneg (show 0 ≤ b' - z.2 by omega)
        have e2 := Int.toNat_of_nonneg (show 0 ≤ a' - z.1 by omega)
        rcases hlt with h | ⟨h1, h2⟩
        · exact ihr _ (by omega) _ z hz e1.symm e2.symm
        · exact ihc _ (by omega) z hz (by omega) e2.symm
      rcases hj with rfl | rfl | rfl
      · by_cases h1 : p + dirVec 1 ∈ D
        · have e1 : ecRch D (x0, y0 - 1) p (p + dirVec 1) :=
            ec_rch_adj hp h1 (Or.inl ⟨rfl, h1⟩) (fun h => absurd h.2 (by decide))
          have c0 := ec_c0 p
          have e2 := IH (p + dirVec 0) hpj (Or.inr ⟨c0.2, by omega⟩) 2 (Or.inr (Or.inr rfl))
            (by rw [add_assoc, ec_v02]; exact h1)
          rw [add_assoc, ec_v02] at e2
          exact ec_rch_trans e1 (ec_rch_symm e2)
        · exact ec_rch_adj hp hpj (Or.inr (Or.inl ⟨rfl, hpj, h1⟩)) (fun h => absurd h.2 (by decide))
      · exact ec_rch_adj hp hpj (Or.inl ⟨rfl, hpj⟩) (fun h => absurd h.2 (by decide))
      · by_cases h1 : p + dirVec 1 ∈ D
        · have e1 : ecRch D (x0, y0 - 1) p (p + dirVec 1) :=
            ec_rch_adj hp h1 (Or.inl ⟨rfl, h1⟩) (fun h => absurd h.2 (by decide))
          have c2 := ec_c2 p
          have e2 := IH (p + dirVec 2) hpj (Or.inl (by omega)) 0 (Or.inl rfl)
            (by rw [add_assoc, ec_v20]; exact h1)
          rw [add_assoc, ec_v20] at e2
          exact ec_rch_trans e1 (ec_rch_symm e2)
        · by_cases hq : p = (x0, y0 - 1)
          · subst hq
            have hb0 : a < x0 ∧ x0 < a' ∧ b < y0 ∧ y0 < b' := hin _ h0
            have hq0 : (x0, y0 - 1) + dirVec 0 ∈ D := by
              rw [ec_e0]
              exact ec_memD hD (by omega) (by omega) (by omega) (by omega)
                (fun hF => by have : y0 ≤ y0 - 1 := hy0 _ hF; omega)
            have e0 : ecRch D (x0, y0 - 1) (x0, y0 - 1) ((x0, y0 - 1) + dirVec 0) :=
              ec_rch_adj hp hq0 (Or.inr (Or.inl ⟨rfl, hq0, h1⟩)) (fun h => absurd h.2 (by decide))
            rw [ec_e0] at e0
            have hsp := ec_special hD hin h0 hy0 hx0 (fun z hz hlt j' hj' hzj =>
              IH z hz hlt j' (Or.elim hj' (fun h => Or.inl h) (fun h => Or.inr (Or.inl h))) hzj)
            rw [ec_e2, sub_add_cancel]
            exact ec_rch_trans e0 hsp
          · exact ec_rch_adj hp hpj (Or.inr (Or.inr ⟨rfl, hpj, h1⟩)) (fun h => hq h.1)

theorem ec_rch_ladj {D : Finset Node} {qs : Node}
    (hclaim : ∀ p ∈ D, ∀ j : ZMod 6, (j = 0 ∨ j = 1 ∨ j = 2) → p + dirVec j ∈ D →
      ecRch D qs p (p + dirVec j))
    {u w : Node} (hu : u ∈ D) (hw : w ∈ D) (hadj : lattice.Adj u w) : ecRch D qs u w := by
  obtain ⟨d, rfl⟩ := (vb_adj_iff _ _).1 hadj
  rcases ec_six d with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hclaim u hu 0 (Or.inl rfl) hw
  · exact hclaim u hu 1 (Or.inr (Or.inl rfl)) hw
  · exact hclaim u hu 2 (Or.inr (Or.inr rfl)) hw
  · have h := hclaim (u + dirVec 3) hw 0 (Or.inl rfl) (by rw [add_assoc, ec_v30, add_zero]; exact hu)
    rw [add_assoc, ec_v30, add_zero] at h
    exact ec_rch_symm h
  · have h := hclaim (u + dirVec 4) hw 1 (Or.inr (Or.inl rfl))
      (by rw [add_assoc, ec_v41, add_zero]; exact hu)
    rw [add_assoc, ec_v41, add_zero] at h
    exact ec_rch_symm h
  · have h := hclaim (u + dirVec 5) hw 2 (Or.inr (Or.inr rfl))
      (by rw [add_assoc, ec_v52, add_zero]; exact hu)
    rw [add_assoc, ec_v52, add_zero] at h
    exact ec_rch_symm h

theorem ec_bdry_of {a a' b b' : ℤ} {q : Node} {d : ZMod 6} (h1 : q ∈ ecBox a a' b b')
    (h2 : q + dirVec d ∉ ecBox a a' b b') : q.1 = a ∨ q.1 = a' ∨ q.2 = b ∨ q.2 = b' := by
  have hb := ec_bnd d
  rw [ec_mem_box] at h1 h2
  rw [Prod.fst_add, Prod.snd_add] at h2
  omega

set_option maxHeartbeats 800000 in
theorem ec_bdry {F D : Finset Node} {qs : Node} {a a' b b' : ℤ}
    (hD : ∀ q, q ∈ D ↔ (a ≤ q.1 ∧ q.1 ≤ a' ∧ b ≤ q.2 ∧ q.2 ≤ b') ∧ q ∉ F)
    (hin : ∀ p ∈ F, a < p.1 ∧ p.1 < a' ∧ b < p.2 ∧ p.2 < b') (hab : a ≤ a') (hbb : b ≤ b')
    (hclaim : ∀ p ∈ D, ∀ j : ZMod 6, (j = 0 ∨ j = 1 ∨ j = 2) → p + dirVec j ∈ D →
      ecRch D qs p (p + dirVec j))
    {u : Node} (hu : u ∈ D) (hb : u.1 = a ∨ u.1 = a' ∨ u.2 = b ∨ u.2 = b') :
    ecRch D qs u (a', b') := by
  have stR : ∀ z y : ℤ, (z, y) ∈ D → (z + 1, y) ∈ D → ecRch D qs (z, y) (z + 1, y) := by
    intro z y h1 h2
    have h := hclaim (z, y) h1 0 (Or.inl rfl) (by rw [ec_e0]; exact h2)
    rwa [ec_e0] at h
  have stC : ∀ x z : ℤ, (x, z) ∈ D → (x, z + 1) ∈ D → ecRch D qs (x, z) (x, z + 1) := by
    intro x z h1 h2
    have h := hclaim (x, z) h1 1 (Or.inr (Or.inl rfl)) (by rw [ec_e1]; exact h2)
    rwa [ec_e1] at h
  have mTop : ∀ z : ℤ, a ≤ z → z ≤ a' → (z, b') ∈ D := fun z h1 h2 =>
    ec_memD hD h1 h2 hbb le_rfl (fun hF => by have : b' < b' := (hin _ hF).2.2.2; omega)
  have mBot : ∀ z : ℤ, a ≤ z → z ≤ a' → (z, b) ∈ D := fun z h1 h2 =>
    ec_memD hD h1 h2 le_rfl hbb (fun hF => by have : b < b := (hin _ hF).2.2.1; omega)
  have mLeft : ∀ z : ℤ, b ≤ z → z ≤ b' → (a, z) ∈ D := fun z h1 h2 =>
    ec_memD hD le_rfl hab h1 h2 (fun hF => by have : a < a := (hin _ hF).1; omega)
  have mRight : ∀ z : ℤ, b ≤ z → z ≤ b' → (a', z) ∈ D := fun z h1 h2 =>
    ec_memD hD hab le_rfl h1 h2 (fun hF => by have : a' < a' := (hin _ hF).2.1; omega)
  have top : ∀ z : ℤ, a ≤ z → z ≤ a' → ecRch D qs (z, b') (a', b') := fun z h1 h2 =>
    ec_row h2 (mTop z h1 h2) (fun w hw1 hw2 =>
      stR w b' (mTop w (by omega) (by omega)) (mTop (w + 1) (by omega) (by omega)))
  have right : ∀ z : ℤ, b ≤ z → z ≤ b' → ecRch D qs (a', z) (a', b') := fun z h1 h2 =>
    ec_col h2 (mRight z h1 h2) (fun w hw1 hw2 =>
      stC a' w (mRight w (by omega) (by omega)) (mRight (w + 1) (by omega) (by omega)))
  obtain ⟨ux, uy⟩ := u
  have hub := ((hD _).1 hu).1
  have hx1 : a ≤ ux := hub.1
  have hx2 : ux ≤ a' := hub.2.1
  have hy1 : b ≤ uy := hub.2.2.1
  have hy2 : uy ≤ b' := hub.2.2.2
  rcases hb with h | h | h | h
  · have h' : ux = a := h
    rw [h']
    exact ec_rch_trans (ec_col hy2 (mLeft uy hy1 hy2) (fun w hw1 hw2 =>
      stC a w (mLeft w (by omega) (by omega)) (mLeft (w + 1) (by omega) (by omega))))
      (top a le_rfl hab)
  · have h' : ux = a' := h
    rw [h']
    exact right uy hy1 hy2
  · have h' : uy = b := h
    rw [h']
    exact ec_rch_trans (ec_row hx2 (mBot ux hx1 hx2) (fun w hw1 hw2 =>
      stR w b (mBot w (by omega) (by omega)) (mBot (w + 1) (by omega) (by omega))))
      (right b le_rfl hbb)
  · have h' : uy = b' := h
    rw [h']
    exact top ux hx1 hx2

theorem ec_escape {F D : Finset Node} {qs : Node} {a a' b b' : ℤ}
    (hD : ∀ q, q ∈ D ↔ (a ≤ q.1 ∧ q.1 ≤ a' ∧ b ≤ q.2 ∧ q.2 ≤ b') ∧ q ∉ F)
    (hin : ∀ p ∈ F, a < p.1 ∧ p.1 < a' ∧ b < p.2 ∧ p.2 < b') (hab : a ≤ a') (hbb : b ≤ b')
    (hclaim : ∀ p ∈ D, ∀ j : ZMod 6, (j = 0 ∨ j = 1 ∨ j = 2) → p + dirVec j ∈ D →
      ecRch D qs p (p + dirVec j))
    (s t : ((↑F : Set Node)ᶜ : Set Node)) (w : (lattice.induce ((↑F : Set Node)ᶜ)).Walk s t) :
    s.1 ∈ ecBox a a' b b' → t.1 ∉ ecBox a a' b b' → ecRch D qs s.1 (a', b') := by
  induction w with
  | nil => intro hs ht; exact absurd hs ht
  | @cons s m t hadj w ih =>
    intro hs ht
    have hsD : s.1 ∈ D := (hD _).2 ⟨ec_mem_box.1 hs, s.2⟩
    by_cases hm : m.1 ∈ ecBox a a' b b'
    · have hmD : m.1 ∈ D := (hD _).2 ⟨ec_mem_box.1 hm, m.2⟩
      exact ec_rch_trans (ec_rch_ladj hclaim hsD hmD (SimpleGraph.induce_adj.1 hadj)) (ih hm ht)
    · obtain ⟨d, hd⟩ := (vb_adj_iff _ _).1 (SimpleGraph.induce_adj.1 hadj)
      refine ec_bdry hD hin hab hbb hclaim hsD (ec_bdry_of (d := d) hs ?_)
      rw [← hd]
      exact hm

theorem ec_exists_out {S : Set Node} (hS : ¬ S.Finite) (B : Finset Node) : ∃ y ∈ S, y ∉ B := by
  by_contra hcon
  exact hS (B.finite_toSet.subset (fun y hy =>
    Classical.byContradiction (fun hyB => hcon ⟨y, hy, hyB⟩)))

theorem ec_connected {F D : Finset Node} {qs : Node} {a a' b b' : ℤ}
    (hD : ∀ q, q ∈ D ↔ (a ≤ q.1 ∧ q.1 ≤ a' ∧ b ≤ q.2 ∧ q.2 ≤ b') ∧ q ∉ F)
    (hin : ∀ p ∈ F, a < p.1 ∧ p.1 < a' ∧ b < p.2 ∧ p.2 < b') (hab : a ≤ a') (hbb : b ≤ b')
    (hclaim : ∀ p ∈ D, ∀ j : ZMod 6, (j = 0 ∨ j = 1 ∨ j = 2) → p + dirVec j ∈ D →
      ecRch D qs p (p + dirVec j))
    (hhole : ∀ x, ¬ IsHoleNode (↑F : Set Node) x) : (ecH D qs).Connected := by
  have hc : ((a', b') : Node) ∈ D :=
    ec_memD hD hab le_rfl hbb le_rfl (fun hF => by have : a' < a' := (hin _ hF).2.1; omega)
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨(a', b'), hc⟩, fun w => ?_⟩
  have hw := (hD _).1 w.2
  have hnh := hhole w.1
  simp only [IsHoleNode, not_and] at hnh
  have hinf := hnh hw.2
  obtain ⟨y, hy, hyb⟩ := ec_exists_out hinf (ecBox a a' b b')
  obtain ⟨h1, h2, hr⟩ := hy
  obtain ⟨wk⟩ := hr
  obtain ⟨_, _, hreach⟩ :=
    ec_escape hD hin hab hbb hclaim ⟨w.1, h1⟩ ⟨y, h2⟩ wk (ec_mem_box.2 hw.1) hyb
  exact hreach.symm

/-! ### Counting the edges of `ecH` -/

/-- The kept half-edges `(p, j)`. -/
def ecK (D : Finset Node) : Finset (Node × ZMod 6) :=
  (D ×ˢ Finset.univ).filter (fun x => ecKept D x.1 x.2)

/-- The kept half-edges minus the removed one. -/
def ecK' (D : Finset Node) (qs : Node) : Finset (Node × ZMod 6) := (ecK D).erase (qs, 2)

theorem ec_kept_mem {D : Finset Node} {p : Node} {j : ZMod 6} (h : ecKept D p j) :
    p + dirVec j ∈ D := by
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h, -⟩ | ⟨rfl, h, -⟩ <;> exact h

theorem ec_memK' {D : Finset Node} {qs : Node} {x : Node × ZMod 6} (h : x ∈ ecK' D qs) :
    x.1 ∈ D ∧ x.1 + dirVec x.2 ∈ D ∧ ecKept D x.1 x.2 ∧ ¬ (x.1 = qs ∧ x.2 = 2) := by
  rw [ecK', Finset.mem_erase, ecK, Finset.mem_filter, Finset.mem_product] at h
  obtain ⟨hne, ⟨hD, -⟩, hk⟩ := h
  exact ⟨hD, ec_kept_mem hk, hk, fun ⟨h1, h2⟩ => hne (Prod.ext h1 h2)⟩

/-- A kept half-edge as an edge of `ecH`. -/
def ecPhi (D : Finset Node) (qs : Node) (x : {x // x ∈ ecK' D qs}) : (ecH D qs).edgeSet :=
  ⟨s(⟨x.1.1, (ec_memK' x.2).1⟩, ⟨x.1.1 + dirVec x.1.2, (ec_memK' x.2).2.1⟩), by
    rw [SimpleGraph.mem_edgeSet]
    exact ec_adj_of rfl (ec_memK' x.2).2.2.1 (ec_memK' x.2).2.2.2⟩

theorem ec_phi_surj (D : Finset Node) (qs : Node) : Function.Surjective (ecPhi D qs) := by
  rintro ⟨e, he⟩
  induction e using Sym2.ind with
  | h u w =>
    have he' : (ecH D qs).Adj u w := he
    rw [ecH, SimpleGraph.fromRel_adj] at he'
    obtain ⟨-, ⟨j, hw, hk, hs⟩ | ⟨j, hw, hk, hs⟩⟩ := he'
    · have hmem : (u.1, j) ∈ ecK' D qs := by
        rw [ecK', Finset.mem_erase, ecK, Finset.mem_filter, Finset.mem_product]
        exact ⟨fun h => hs ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩,
          ⟨u.2, Finset.mem_univ _⟩, hk⟩
      refine ⟨⟨(u.1, j), hmem⟩, Subtype.ext ?_⟩
      show s(_, _) = s(u, w)
      rw [Sym2.eq_iff]
      exact Or.inl ⟨Subtype.ext rfl, Subtype.ext hw.symm⟩
    · have hmem : (w.1, j) ∈ ecK' D qs := by
        rw [ecK', Finset.mem_erase, ecK, Finset.mem_filter, Finset.mem_product]
        exact ⟨fun h => hs ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩,
          ⟨w.2, Finset.mem_univ _⟩, hk⟩
      refine ⟨⟨(w.1, j), hmem⟩, Subtype.ext ?_⟩
      show s(_, _) = s(u, w)
      rw [Sym2.eq_iff]
      exact Or.inr ⟨Subtype.ext rfl, Subtype.ext hw.symm⟩

set_option maxHeartbeats 800000 in
theorem ec_K_count (D : Finset Node) :
    ((ecK D).card : ℤ) + ((D.filter (ecRmin D)).card : ℤ) =
      (D.card : ℤ) + ((D.filter (ecRsad D)).card : ℤ) := by
  have key : ∀ p, ∑ j : ZMod 6, ec1 (ecKept D p j) = 1 + ec1 (ecRsad D p) - ec1 (ecRmin D p) := by
    intro p
    rw [ec_sum6]
    by_cases h0 : p + dirVec 0 ∈ D <;> by_cases h1 : p + dirVec 1 ∈ D <;>
      by_cases h2 : p + dirVec 2 ∈ D <;> simp +decide [ec1, ecKept, ecRmin, ecRsad, h0, h1, h2]
  rw [ecK, ec_card_filter_eq (D ×ˢ Finset.univ) (fun x => ecKept D x.1 x.2), Finset.sum_product]
  simp only [key]
  rw [ec_card_filter_eq D (ecRmin D), ec_card_filter_eq D (ecRsad D)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    mul_one]
  ring

theorem ec_edge_count (D : Finset Node) (qs : Node) (hq : (qs, (2 : ZMod 6)) ∈ ecK D) :
    Nat.card (ecH D qs).edgeSet + 1 + (D.filter (ecRmin D)).card ≤
      D.card + (D.filter (ecRsad D)).card := by
  have h1 : Nat.card (ecH D qs).edgeSet ≤ (ecK' D qs).card := by
    have h := Nat.card_le_card_of_surjective (ecPhi D qs) (ec_phi_surj D qs)
    rw [Nat.card_eq_finsetCard] at h
    exact h
  have h2 : (ecK' D qs).card + 1 = (ecK D).card := Finset.card_erase_add_one hq
  have h3 := ec_K_count D
  omega

/-- **The graph bound**: in the complement `D` of a hole-free set strictly inside a box, there are
at most as many reverse-sweep minima as reverse-sweep saddles. -/
theorem ec_dual {F : Finset Node} {a a' b b' x0 y0 : ℤ} (hab : a ≤ a') (hbb : b ≤ b')
    (hin : ∀ p ∈ F, a < p.1 ∧ p.1 < a' ∧ b < p.2 ∧ p.2 < b')
    (hhole : ∀ x, ¬ IsHoleNode (↑F : Set Node) x) (h0 : (x0, y0) ∈ F)
    (hy0 : ∀ p ∈ F, y0 ≤ p.2) (hx0 : ∀ p ∈ F, p.2 = y0 → x0 ≤ p.1) :
    ((ecBox a a' b b' \ F).filter (ecRmin (ecBox a a' b b' \ F))).card ≤
      ((ecBox a a' b b' \ F).filter (ecRsad (ecBox a a' b b' \ F))).card := by
  have hD : ∀ q, q ∈ ecBox a a' b b' \ F ↔ (a ≤ q.1 ∧ q.1 ≤ a' ∧ b ≤ q.2 ∧ q.2 ≤ b') ∧ q ∉ F := by
    intro q
    rw [Finset.mem_sdiff, ec_mem_box]
  have hclaim := ec_claim hD hin h0 hy0 hx0
  have hconn := ec_connected hD hin hab hbb hclaim hhole
  have hb0 : a < x0 ∧ x0 < a' ∧ b < y0 ∧ y0 < b' := hin _ h0
  have hq : ((x0, y0 - 1), (2 : ZMod 6)) ∈ ecK (ecBox a a' b b' \ F) := by
    rw [ecK, Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨ec_memD hD (by omega) (by omega) (by omega) (by omega)
      (fun hF => by have : y0 ≤ y0 - 1 := hy0 _ hF; omega), Finset.mem_univ _⟩,
      Or.inr (Or.inr ⟨rfl, ?_, ?_⟩)⟩
    · show (x0, y0 - 1) + dirVec 2 ∈ ecBox a a' b b' \ F
      rw [ec_e2, sub_add_cancel]
      exact ec_memD hD (by omega) (by omega) (by omega) (by omega)
        (fun hF => by have : x0 ≤ x0 - 1 := hx0 _ hF rfl; omega)
    · show (x0, y0 - 1) + dirVec 1 ∉ ecBox a a' b b' \ F
      rw [ec_e1, sub_add_cancel]
      intro h
      exact ((hD _).1 h).2 h0
  have hcount := ec_edge_count _ _ hq
  have hV := hconn.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_finsetCard] at hV
  omega

/-! ## Discharging -/

/-- The nodes whose contracted neighbours form an arc of three directions. -/
def ecA (F : Finset Node) : Finset Node :=
  F.filter (fun f => ∃ d : ZMod 6, vbT (↑F : Set Node) f = {d - 1, d, d + 1})

/-- The centre direction of such a node. -/
def ecDd (F : Finset Node) (f : Node) : ZMod 6 :=
  if h : ∃ d : ZMod 6, vbT (↑F : Set Node) f = {d - 1, d, d + 1} then h.choose else 0

/-- The counter-clockwise side, which receives the charge of a three-arc node. -/
def ecG (F : Finset Node) (f : Node) : Node := f + dirVec (ecDd F f + 1)

theorem ec_dd_spec {F : Finset Node} {f : Node} (hf : f ∈ ecA F) :
    vbT (↑F : Set Node) f = {ecDd F f - 1, ecDd F f, ecDd F f + 1} := by
  have h := (Finset.mem_filter.1 hf).2
  unfold ecDd
  split_ifs
  exact h.choose_spec

/-- The geometry of a three-arc node `f` whose centre `f + dirVec d` has degree at most three:
in the pattern of the counter-clockwise side `r = f + dirVec (d + 1)`, the pair `f, f + dirVec d`
is a maximal two-arc starting in the direction `d + 4` of `f`. -/
theorem ec_fail_geom {F : Finset Node} {f : Node} {d : ZMod 6} (hf : f ∈ F)
    (hd : vbT (↑F : Set Node) f = {d - 1, d, d + 1})
    (hq : deg (↑F : Set Node) (f + dirVec d) ≤ 3) :
    f + dirVec (d + 1) + dirVec (d + 4) = f ∧
      d + 4 ∈ vbT (↑F : Set Node) (f + dirVec (d + 1)) ∧
      d + 4 + 1 ∈ vbT (↑F : Set Node) (f + dirVec (d + 1)) ∧
      d + 4 - 1 ∉ vbT (↑F : Set Node) (f + dirVec (d + 1)) ∧
      d + 4 + 2 ∉ vbT (↑F : Set Node) (f + dirVec (d + 1)) := by
  have hT : ∀ e, e ∈ ({d - 1, d, d + 1} : Finset (ZMod 6)) → f + dirVec e ∈ F := by
    intro e he
    rw [← ec_mem_vbT, hd]
    exact he
  have h1 : f + dirVec (d - 1) ∈ F := hT _ (by simp)
  have h2 : f + dirVec d ∈ F := hT _ (by simp)
  have h3 : f + dirVec (d + 1) ∈ F := hT _ (by simp)
  have hn2 : f + dirVec (d + 2) ∉ F := by
    rw [← ec_mem_vbT, hd]
    exact ec_n2 d
  have hqT : ({d + 2, d + 3, d + 4} : Finset (ZMod 6)) = vbT (↑F : Set Node) (f + dirVec d) := by
    apply Finset.eq_of_subset_of_card_le
    · intro e he
      rw [ec_mem_vbT]
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · rw [add_assoc, ec_i02]; exact h3
      · rw [add_assoc, ec_i03, add_zero]; exact hf
      · rw [add_assoc, ec_i04]; exact h1
    · rw [ec_card3]
      exact hq
  have hq1 : f + dirVec d + dirVec (d + 1) ∉ F := by
    rw [← ec_mem_vbT, ← hqT]
    exact ec_n1 d
  have hid : f + dirVec (d + 1) + dirVec (d + 4) = f := by
    rw [add_assoc, ec_i14, add_zero]
  refine ⟨hid, ?_, ?_, ?_, ?_⟩
  · rw [ec_mem_vbT, hid]; exact hf
  · rw [ec_mem_vbT, ec_z45, add_assoc, ec_i15]; exact h2
  · rw [ec_mem_vbT, ec_z43, add_assoc, ec_i13]; exact hn2
  · rw [ec_mem_vbT, ec_z42, add_right_comm]; exact hq1

set_option maxHeartbeats 800000 in
/-- **Discharging**: if no node of a set without isolated nodes is good, the local terms sum to
at most zero. -/
theorem ec_discharge (F : Finset Node) (hdeg : ∀ p ∈ F, (vbT (↑F : Set Node) p).Nonempty)
    (H0 : ∀ p ∈ F, ¬ ecGood (↑F : Set Node) p) :
    ∑ p ∈ F, ecL (vbT (↑F : Set Node) p) ≤ 0 := by
  have hgeo : ∀ f ∈ ecA F, ecG F f + dirVec (ecDd F f + 4) = f ∧
      ecDd F f + 4 ∈ vbT (↑F : Set Node) (ecG F f) ∧
      ecDd F f + 4 + 1 ∈ vbT (↑F : Set Node) (ecG F f) ∧
      ecDd F f + 4 - 1 ∉ vbT (↑F : Set Node) (ecG F f) ∧
      ecDd F f + 4 + 2 ∉ vbT (↑F : Set Node) (ecG F f) := by
    intro f hf
    have hfF : f ∈ F := (Finset.mem_filter.1 hf).1
    exact ec_fail_geom hfF (ec_dd_spec hf) (ec_deg_center (ec_dd_spec hf) (H0 f hfF))
  have hgF : ∀ f ∈ ecA F, ecG F f ∈ F := by
    intro f hf
    show f + dirVec (ecDd F f + 1) ∈ F
    rw [← ec_mem_vbT, ec_dd_spec hf]
    simp
  have hfib : ∀ r ∈ F, ((ecA F).filter (fun f => ecG F f = r)).card ≤
      (Finset.univ.filter (fun j : ZMod 6 => j ∈ vbT (↑F : Set Node) r ∧
        j + 1 ∈ vbT (↑F : Set Node) r ∧ j - 1 ∉ vbT (↑F : Set Node) r ∧
          j + 2 ∉ vbT (↑F : Set Node) r)).card := by
    intro r _
    apply Finset.card_le_card_of_injOn (fun f => ecDd F f + 4)
    · intro f hf
      simp only [Finset.mem_coe, Finset.mem_filter] at hf
      obtain ⟨hfA, hgr⟩ := hf
      obtain ⟨-, h1, h2, h3, h4⟩ := hgeo f hfA
      rw [hgr] at h1 h2 h3 h4
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨h1, h2, h3, h4⟩
    · intro f1 hf1 f2 hf2 heq
      simp only [Finset.mem_coe, Finset.mem_filter] at hf1 hf2
      have e1 := (hgeo f1 hf1.1).1
      have e2 := (hgeo f2 hf2.1).1
      rw [hf1.2] at e1
      rw [hf2.2] at e2
      have heq' : ecDd F f1 + 4 = ecDd F f2 + 4 := heq
      calc f1 = r + dirVec (ecDd F f1 + 4) := e1.symm
        _ = r + dirVec (ecDd F f2 + 4) := by rw [heq']
        _ = f2 := e2
  have hfib0 : ∀ r ∈ ecA F, (ecA F).filter (fun f => ecG F f = r) = ∅ := by
    intro r hr
    apply Finset.filter_false_of_mem
    intro f hf hgr
    obtain ⟨-, h1, h2, h3, h4⟩ := hgeo f hf
    rw [hgr, ec_dd_spec hr] at h1 h2 h3 h4
    rcases ec_LocC _ _ h1 h2 with h | h
    · exact h3 h
    · exact h4 h
  have hterm : ∀ r ∈ F, ecL (vbT (↑F : Set Node) r) - ec1 (r ∈ ecA F) +
      (((ecA F).filter (fun f => ecG F f = r)).card : ℤ) ≤ 0 := by
    intro r hr
    by_cases hrA : r ∈ ecA F
    · rw [hfib0 r hrA, Finset.card_empty, ec_dd_spec hrA, ec_LocB]
      simp [ec1, hrA]
    · have h0 : ec1 (r ∈ ecA F) = 0 := by simp [ec1, hrA]
      rw [h0]
      rcases ec_LocA (vbT (↑F : Set Node) r) with h | h | ⟨d, h⟩ | ⟨d, h⟩ | ⟨d, h⟩
      · have hν : (((ecA F).filter (fun f => ecG F f = r)).card : ℤ) ≤
            ecNu (vbT (↑F : Set Node) r) := by
          unfold ecNu
          exact_mod_cast hfib r hr
        linarith
      · exact absurd h (hdeg r hr).ne_empty
      · exact absurd (ec_good1 h) (H0 r hr)
      · exact absurd (ec_good2 h) (H0 r hr)
      · exact absurd (Finset.mem_filter.2 ⟨hr, d, h⟩) hrA
  have hA1 : ((ecA F).card : ℤ) = ∑ r ∈ F, ec1 (r ∈ ecA F) := by
    have hfil : F.filter (fun r => r ∈ ecA F) = ecA F := by
      ext x
      simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨(Finset.mem_filter.1 h).1, h⟩⟩
    calc ((ecA F).card : ℤ) = ((F.filter (fun r => r ∈ ecA F)).card : ℤ) := by rw [hfil]
      _ = ∑ r ∈ F, ec1 (r ∈ ecA F) := ec_card_filter_eq F (fun r => r ∈ ecA F)
  have hA2 : ((ecA F).card : ℤ) =
      ∑ r ∈ F, (((ecA F).filter (fun f => ecG F f = r)).card : ℤ) := by
    have h := Finset.card_eq_sum_card_fiberwise (f := ecG F) (s := ecA F) (t := F)
      (fun f hf => hgF f hf)
    exact_mod_cast h
  have hsplit : ∑ r ∈ F, (ecL (vbT (↑F : Set Node) r) - ec1 (r ∈ ecA F) +
      (((ecA F).filter (fun f => ecG F f = r)).card : ℤ)) =
      ∑ r ∈ F, ecL (vbT (↑F : Set Node) r) - ∑ r ∈ F, ec1 (r ∈ ecA F) +
        ∑ r ∈ F, (((ecA F).filter (fun f => ecG F f = r)).card : ℤ) := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hnp := Finset.sum_nonpos hterm
  linarith

theorem ec_first_step {V : Type*} {G : SimpleGraph V} {u v : V} (w : G.Walk u v) (h : u ≠ v) :
    ∃ m, G.Adj u m := by
  cases w with
  | nil => exact absurd rfl h
  | cons hadj _ => exact ⟨_, hadj⟩

/-- **P1, topological core** ([DAngelo2020Silent] proof of Theorem 1, pp. 207624-5). -/
theorem exists_good_node {C : Set Node} (hC : Good C) (hF : ¬ Final C) :
    ∃ p ∈ C, (∃ d : ZMod 6, N1 C p = {p + dirVec d} ∨
        N1 C p = {p + dirVec d, p + dirVec (d + 1)}) ∨
      ∃ d : ZMod 6, N1 C p = {p + dirVec (d - 1), p + dirVec d, p + dirVec (d + 1)} ∧
        (deg C (p + dirVec (d - 1)) ≤ 2 ∨ deg C (p + dirVec (d + 1)) ≤ 2 ∨
          3 < deg C (p + dirVec d)) := by
  obtain ⟨F, rfl⟩ := hC.1.exists_finset_coe
  by_contra hne
  have H0 : ∀ p ∈ F, ¬ ecGood (↑F : Set Node) p := fun p hp hg => hne ⟨p, hp, hg⟩
  have hconn : ConnectedShape (↑F : Set Node) := hC.2.2.1
  have hhole : ∀ x, ¬ IsHoleNode (↑F : Set Node) x := hC.2.2.2
  obtain ⟨x00, hx00⟩ := hC.2.1
  have hFne : F.Nonempty := ⟨x00, hx00⟩
  have hdeg : ∀ p ∈ F, (vbT (↑F : Set Node) p).Nonempty := by
    intro p hp
    have hother : ∃ y ∈ F, y ≠ p := by
      by_contra hcon
      refine hF ⟨⟨p, hp⟩, fun x hx y hy hxy => absurd ?_ hxy⟩
      have hx' : x = p := Classical.byContradiction (fun h => hcon ⟨x, hx, h⟩)
      have hy' : y = p := Classical.byContradiction (fun h => hcon ⟨y, hy, h⟩)
      rw [hx', hy']
    obtain ⟨y, hy, hyp⟩ := hother
    obtain ⟨wk⟩ := hconn.preconnected ⟨p, hp⟩ ⟨y, hy⟩
    obtain ⟨m, hm⟩ := ec_first_step wk (fun h => hyp (congrArg Subtype.val h).symm)
    obtain ⟨d, hd⟩ := (vb_adj_iff _ _).1 (SimpleGraph.induce_adj.1 hm)
    refine ⟨d, ec_mem_vbT.2 ?_⟩
    have hmF := m.2
    rw [hd] at hmF
    exact hmF
  obtain ⟨px, hpx, hminx⟩ := F.exists_min_image Prod.fst hFne
  obtain ⟨qx, hqx, hmaxx⟩ := F.exists_max_image Prod.fst hFne
  obtain ⟨py, hpy, hminy⟩ := F.exists_min_image Prod.snd hFne
  obtain ⟨qy, hqy, hmaxy⟩ := F.exists_max_image Prod.snd hFne
  have hin : ∀ p ∈ F, px.1 - 1 < p.1 ∧ p.1 < qx.1 + 1 ∧ py.2 - 1 < p.2 ∧ p.2 < qy.2 + 1 := by
    intro p hp
    have h1 := hminx p hp
    have h2 := hmaxx p hp
    have h3 := hminy p hp
    have h4 := hmaxy p hp
    omega
  have hab : px.1 - 1 ≤ qx.1 + 1 := by have := hmaxx px hpx; omega
  have hbb : py.2 - 1 ≤ qy.2 + 1 := by have := hmaxy py hpy; omega
  obtain ⟨p1, hp1, hmin1⟩ := (F.filter (fun p => p.2 = py.2)).exists_min_image Prod.fst
    ⟨py, Finset.mem_filter.2 ⟨hpy, rfl⟩⟩
  have hp1F : p1 ∈ F := (Finset.mem_filter.1 hp1).1
  have hp1y : p1.2 = py.2 := (Finset.mem_filter.1 hp1).2
  have h0 : (p1.1, py.2) ∈ F := by
    rw [← hp1y]
    exact hp1F
  have hx0 : ∀ p ∈ F, p.2 = py.2 → p1.1 ≤ p.1 := fun p hp h =>
    hmin1 p (Finset.mem_filter.2 ⟨hp, h⟩)
  have e1 := ec_count F
  have e2 := ec_rsad_card F (px.1 - 1) (qx.1 + 1) (py.2 - 1) (qy.2 + 1) hin
  have e3 := ec_rmin_card F (px.1 - 1) (qx.1 + 1) (py.2 - 1) (qy.2 + 1) hab hbb hin
  have e4 := ec_dual hab hbb hin hhole h0 hminy hx0
  have hsum : 6 ≤ ∑ p ∈ F, ecL (vbT (↑F : Set Node) p) := by
    rw [e1]
    omega
  have hle := ec_discharge F hdeg H0
  linarith

end

end MobilityMatters.Survey.LeaderElectionAmoebots.SilbotLesc
