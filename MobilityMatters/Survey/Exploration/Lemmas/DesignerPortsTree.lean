module

public import MobilityMatters.Assemble.GraphAgents.Core
public import Mathlib.Combinatorics.SimpleGraph.Metric

@[expose] public section

/-!
# Port labellings by rank and spanning trees by parent maps (shared lemmas of `designer-ports`)

Moved without change on 23 Dec 2026 (hub task 6381) from `DesignerPortsIlcinkas.lean` (hub task
137), in the same namespace, so that the row files of the variant `exploration/designer-ports`
share them: the ports of a node are its neighbours ranked by an injective key; a rooted spanning
tree is a parent map with a root edge whose two ends are each other's parent.

| source | Lean name | status |
|---|---|---|
| ports by rank, a port graph on the instance's graph | `rk`, `nbrAt`, `rankPG`, `rankPG_compat`, `nbrs_card_le` | DEFINED / PROVED |
| [Ilcinkas2008Ports] §2.1 p. 4, the key of Small-Ports | `cls`, `tkey` | DEFINED |
| [Ilcinkas2008Ports] p. 6, spanning tree with a root edge and its subtrees | `TreeCert` | DEFINED |
| the breadth-first tree is one; every connected graph with two nodes has one | `bfsCert`, `exists_cert` | PROVED |
-/

noncomputable section

open Classical

namespace MobilityMatters.Survey.Exploration.DesignerPortsIlcinkas

open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents

/-! ## Ports by rank -/

section Rank

variable {V : Type*} [Fintype V] (H : SimpleGraph V) (key : V → V → ℕ)

/-- The neighbours of `v`. -/
def nbrs (v : V) : Finset V := Finset.univ.filter (H.Adj v)

/-- Membership in `nbrs H v` is exactly adjacency: `u ∈ nbrs H v` holds iff `H.Adj v u`, since `nbrs H v` is the set of vertices adjacent to `v`. -/
theorem mem_nbrs {v u : V} : u ∈ nbrs H v ↔ H.Adj v u := by
  simp [nbrs]

/-- The **rank** of the neighbour `u` of `v`: the number of neighbours of `v` with a smaller key. -/
def rk (v u : V) : ℕ := ((nbrs H v).filter (fun u' => key v u' < key v u)).card

/-- The rank `rk H key v u` of a neighbour `u` of `v` is a valid port index: it counts the neighbours of `v` whose key is smaller than `key v u`, so it is strictly below the number `(nbrs H v).card` of neighbours. The hypothesis `hu` says `u` is one of those neighbours. -/
theorem rk_lt {v u : V} (hu : u ∈ nbrs H v) : rk H key v u < (nbrs H v).card := by
  unfold rk
  apply Finset.card_lt_card
  rw [Finset.filter_ssubset]
  exact ⟨u, hu, lt_irrefl _⟩

/-- Rank is strictly monotone in the key: if `u₁` is a neighbour of `v` and `key v u₁ < key v u₂`, then `rk H key v u₁ < rk H key v u₂`. No hypothesis on `u₂` is needed, as every neighbour counted for `u₁` is also counted for `u₂`, plus `u₁` itself. -/
theorem rk_lt_rk {v u₁ u₂ : V} (hu₁ : u₁ ∈ nbrs H v) (h : key v u₁ < key v u₂) :
    rk H key v u₁ < rk H key v u₂ := by
  unfold rk
  apply Finset.card_lt_card
  refine ⟨fun x hx => ?_, fun hsub => ?_⟩
  · rw [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, lt_trans hx.2 h⟩
  · have := hsub (Finset.mem_filter.mpr ⟨hu₁, h⟩)
    rw [Finset.mem_filter] at this
    exact lt_irrefl _ this.2

variable (hkey : ∀ v, Function.Injective (key v))
include hkey

/-- Rank determines the neighbour: if `u₁` and `u₂` are both neighbours of `v` and have the same rank under `key`, then `u₁ = u₂`. This uses the injectivity hypothesis `hkey` (each `key v` is injective), so that equal keys already force equal neighbours. -/
theorem rk_inj {v u₁ u₂ : V} (hu₁ : u₁ ∈ nbrs H v) (hu₂ : u₂ ∈ nbrs H v)
    (h : rk H key v u₁ = rk H key v u₂) : u₁ = u₂ := by
  rcases lt_trichotomy (key v u₁) (key v u₂) with hl | hl | hl
  · exact absurd h (ne_of_lt (rk_lt_rk H key hu₁ hl))
  · exact hkey v hl
  · exact absurd h.symm (ne_of_lt (rk_lt_rk H key hu₂ hl))

/-- Every port number below the degree is realised: for any `p < (nbrs H v).card` there is a neighbour `u` of `v` whose rank `rk H key v u` is exactly `p`. The ranks of the neighbours are thus all of `Finset.range (nbrs H v).card`. -/
theorem exists_rk (v : V) (p : ℕ) (hp : p < (nbrs H v).card) :
    ∃ u ∈ nbrs H v, rk H key v u = p := by
  have hsub : (nbrs H v).image (rk H key v) ⊆ Finset.range (nbrs H v).card := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_range.mpr (rk_lt H key hu)
  have hcard : (Finset.range (nbrs H v).card).card ≤ ((nbrs H v).image (rk H key v)).card := by
    rw [Finset.card_range, Finset.card_image_of_injOn]
    intro a ha b hb hab
    exact rk_inj H key hkey ha hb hab
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  have hp' : p ∈ (nbrs H v).image (rk H key v) := by
    rw [heq]
    exact Finset.mem_range.mpr hp
  obtain ⟨u, hu, hpu⟩ := Finset.mem_image.mp hp'
  exact ⟨u, hu, hpu⟩

/-- The neighbour of `v` of rank `p` (`v` itself when there is none). -/
def nbrAt (v : V) (p : ℕ) : V :=
  if h : p < (nbrs H v).card then Classical.choose (exists_rk H key hkey v p h) else v

/-- The neighbour of rank `p` is a genuine neighbour with that rank: when `p < (nbrs H v).card`, `nbrAt H key hkey v p` lies in `nbrs H v` and `rk H key v (nbrAt H key hkey v p) = p`. The bound is needed, since `nbrAt` falls back to `v` itself when `p` is out of range. -/
theorem nbrAt_spec {v : V} {p : ℕ} (hp : p < (nbrs H v).card) :
    nbrAt H key hkey v p ∈ nbrs H v ∧ rk H key v (nbrAt H key hkey v p) = p := by
  unfold nbrAt
  simp only [hp, ↓reduceDIte]
  exact Classical.choose_spec (exists_rk H key hkey v p hp)

/-- `nbrAt` inverts `rk` on neighbours: for `u ∈ nbrs H v`, looking up the neighbour of rank `rk H key v u` returns `u` itself. This uses the injectivity of the rank, via `rk_inj`. -/
theorem nbrAt_rk {v u : V} (hu : u ∈ nbrs H v) : nbrAt H key hkey v (rk H key v u) = u := by
  have h := nbrAt_spec H key hkey (rk_lt H key hu)
  exact rk_inj H key hkey h.1 hu h.2

variable (D : ℕ) (hD : ∀ v, (nbrs H v).card ≤ D)

/-- **The port graph of the ranks**: the port `p` of `v` leads to its neighbour of rank `p`. -/
def rankPG : PortGraph V D where
  degree v := (nbrs H v).card
  degree_le := hD
  nbr v p := nbrAt H key hkey v p.val
  nbr_inj v p q hp hq hpq h := by
    apply hpq
    apply Fin.ext
    have e1 := (nbrAt_spec H key hkey hp).2
    have e2 := (nbrAt_spec H key hkey hq).2
    rw [← e1, ← e2, h]
  rev v p := ⟨rk H key (nbrAt H key hkey v p.val) v % D, Nat.mod_lt _ (by have := p.isLt; omega)⟩
  rev_valid v p hp := by
    have hu := (nbrAt_spec H key hkey hp).1
    have hv : v ∈ nbrs H (nbrAt H key hkey v p.val) :=
      (mem_nbrs H).mpr ((mem_nbrs H).mp hu).symm
    have h1 := rk_lt H key hv
    have h2 := hD (nbrAt H key hkey v p.val)
    show rk H key (nbrAt H key hkey v p.val) v % D < _
    rw [Nat.mod_eq_of_lt (by omega)]
    exact h1
  rev_spec v p hp := by
    have hu := (nbrAt_spec H key hkey hp).1
    have hv : v ∈ nbrs H (nbrAt H key hkey v p.val) :=
      (mem_nbrs H).mpr ((mem_nbrs H).mp hu).symm
    have h1 := rk_lt H key hv
    have h2 := hD (nbrAt H key hkey v p.val)
    show nbrAt H key hkey _ (rk H key (nbrAt H key hkey v p.val) v % D) = v
    rw [Nat.mod_eq_of_lt (by omega)]
    exact nbrAt_rk H key hkey hv

/-- The port graph `rankPG` realises exactly the adjacency of `H`: `H.Adj u v` holds iff some port `p : Fin D` of `u` has `p.val` below the degree `(rankPG …).degree u` and leads to `v` via `(rankPG …).nbr u p`. The forward direction uses the rank of `v` among `u`'s neighbours; the reverse uses `nbrAt_spec`. -/
theorem rankPG_compat (u v : V) :
    H.Adj u v ↔ ∃ p : Fin D, p.val < (rankPG H key hkey D hD).degree u ∧
      (rankPG H key hkey D hD).nbr u p = v := by
  constructor
  · intro h
    have hv : v ∈ nbrs H u := (mem_nbrs H).mpr h
    have h1 := rk_lt H key hv
    have h2 := hD u
    exact ⟨⟨rk H key u v, by omega⟩, h1, nbrAt_rk H key hkey hv⟩
  · rintro ⟨p, hp, rfl⟩
    exact (mem_nbrs H).mp (nbrAt_spec H key hkey hp).1

end Rank


/-! ## The tree and the key -/

section Tree

variable {V : Type*} [Fintype V]

/-- `u` is a **child** of `v` for the parent map `par`: `par u = v`, and `u` is not the parent of
`v` (the two ends of the root edge are each other's parent). -/
def IsChild (par : V → V) (v u : V) : Prop := par u = v ∧ u ≠ par v

/-- The children of `v`. -/
def children (par : V → V) (v : V) : Finset V := Finset.univ.filter (IsChild par v)

/-- Membership in `children par v` is exactly being a child: `u ∈ children par v` holds iff `IsChild par v u`, i.e. `par u = v` and `u` is not the parent of `v`. -/
theorem mem_children {par : V → V} {v u : V} : u ∈ children par v ↔ IsChild par v u := by
  simp [children]

/-- **A spanning tree of `H` given by a parent map**, with a root edge `{r, par r}` whose ends are
each other's parent, and the node sets `S v` of the subtrees (the component of `T ∖ {v, par v}`
containing `v`, [Ilcinkas2008Ports] p. 6, "`T'`"). -/
structure TreeCert (H : SimpleGraph V) (par : V → V) where
  adj : ∀ v, H.Adj v (par v)
  r : V
  root : par (par r) = r
  S : V → Finset V
  self_mem : ∀ v, v ∈ S v
  cover : ∀ v x, x ∈ S v → x = v ∨ ∃ u, IsChild par v u ∧ x ∈ S u
  card_le : ∀ v, 1 + ∑ u ∈ children par v, (S u).card ≤ (S v).card
  root_cover : ∀ x, x ∈ S r ∨ x ∈ S (par r)
  root_card : (S r).card + (S (par r)).card ≤ Fintype.card V

/-- The class of the neighbour `u` of `v`: `0` for the parent, `1` for a child, `2` otherwise. -/
def cls (par : V → V) (v u : V) : ℕ := if u = par v then 0 else if par u = v then 1 else 2

omit [Fintype V] in
/-- The class `cls par v u` of `u` relative to `v` is at most `2`: it is `0` for the parent, `1` for a child and `2` otherwise, by definition. No hypothesis on `par`, `v` or `u` is needed. -/
theorem cls_le (par : V → V) (v u : V) : cls par v u ≤ 2 := by
  unfold cls; split_ifs <;> omega

/-- **The key of Small-Ports** ([Ilcinkas2008Ports] p. 4): the parent first, then the children,
then the other neighbours; ties broken by an enumeration of the nodes. -/
def tkey (par : V → V) (v u : V) : ℕ :=
  (Fintype.equivFin V u).val + cls par v u * Fintype.card V

/-- The Small-Ports key `tkey par v` is injective in its second argument: distinct vertices `u₁` and `u₂` get distinct keys at `v`. The key combines the class block `cls par v u * Fintype.card V` with the enumeration index of `u`, so equal keys force equal indices and hence equal vertices. -/
theorem tkey_inj (par : V → V) (v : V) : Function.Injective (tkey par v) := by
  intro u₁ u₂ h
  have h1 : tkey par v u₁ % Fintype.card V = (Fintype.equivFin V u₁).val := by
    unfold tkey; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (Fin.isLt _)]
  have h2 : tkey par v u₂ % Fintype.card V = (Fintype.equivFin V u₂).val := by
    unfold tkey; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (Fin.isLt _)]
  rw [h] at h1
  exact (Fintype.equivFin V).injective (Fin.ext (h1.symm.trans h2))

/-- The key `tkey par v u` stays inside its class block: it is strictly below `(cls par v u + 1) * Fintype.card V`, since it is the class offset `cls par v u * Fintype.card V` plus the enumeration index of `u`, which is below `Fintype.card V`. -/
theorem tkey_lt (par : V → V) (v u : V) :
    tkey par v u < (cls par v u + 1) * Fintype.card V := by
  unfold tkey
  have := (Fintype.equivFin V u).isLt
  rw [Nat.add_mul, one_mul]
  omega

/-- The key `tkey par v u` is at least the offset `cls par v u * Fintype.card V` of its class block:
`tkey` is that offset plus the enumeration index `(Fintype.equivFin V u).val`, which is nonnegative.
No hypothesis on `par`, `v` or `u` is needed. -/
theorem tkey_ge (par : V → V) (v u : V) : cls par v u * Fintype.card V ≤ tkey par v u := by
  unfold tkey; omega

end Tree


/-! ## A breadth-first spanning tree -/

section BFS

variable {V : Type*} [Fintype V] {H : SimpleGraph V} (hconn : H.Connected) (r : V)

omit [Fintype V] in
include hconn in
/-- A vertex other than the root has a neighbour one step closer to the root: from `hv : v ≠ r`
and connectivity `hconn`, there is `u` adjacent to `v` with `H.dist r u + 1 = H.dist r v`. -/
theorem exists_down (v : V) (hv : v ≠ r) : ∃ u, H.Adj v u ∧ H.dist r u + 1 = H.dist r v := by
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist v r
  cases p with
  | nil => exact absurd rfl hv
  | cons h q =>
    rename_i u
    refine ⟨u, h, ?_⟩
    have h1 : H.dist u r ≤ q.length := SimpleGraph.dist_le q
    have h2 : H.dist r v ≤ H.dist r u + H.dist u v := hconn.dist_triangle
    have h3 : H.dist u v = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr h.symm
    rw [SimpleGraph.Walk.length_cons] at hp
    rw [SimpleGraph.dist_comm (u := v)] at hp
    rw [SimpleGraph.dist_comm (u := u)] at h1
    omega

/-- The BFS parent: a neighbour one step closer to `r` (`r` itself at the root). -/
def bpar (v : V) : V := if h : v = r then r else Classical.choose (exists_down hconn r v h)

omit [Fintype V] in
/-- The BFS parent `bpar hconn r v` is one step closer to `r` than `v`: its distance from `r`
is `H.dist r v - 1` (truncated subtraction, so this is `0` at the root, where `bpar` is the
identity). -/
theorem bpar_dist (v : V) : H.dist r (bpar hconn r v) = H.dist r v - 1 := by
  unfold bpar
  split
  · rename_i h; subst h; simp
  · rename_i h
    have := (Classical.choose_spec (exists_down hconn r v h)).2
    omega

omit [Fintype V] in
/-- For `v ≠ r`, the BFS parent `bpar hconn r v` is adjacent to `v`, by the choice in `bpar`
from `exists_down`. -/
theorem bpar_adj (v : V) (hv : v ≠ r) : H.Adj v (bpar hconn r v) := by
  unfold bpar
  rw [dite_eq_right hv]
  exact (Classical.choose_spec (exists_down hconn r v hv)).1

omit [Fintype V] in
/-- Iterating the BFS parent `k` times moves `k` steps closer to `r`: the distance of
`(bpar hconn r)^[k] x` from `r` is `H.dist r x - k` (truncated subtraction). -/
theorem iter_dist (k : ℕ) (x : V) :
    H.dist r ((bpar hconn r)^[k] x) = H.dist r x - k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', bpar_dist, ih]
    omega

omit [Fintype V] in
include hconn in
/-- A vertex other than the root is at positive distance from `r`, using connectivity `hconn`
and `hv : v ≠ r`. -/
theorem dist_pos (v : V) (hv : v ≠ r) : 0 < H.dist r v :=
  Nat.pos_of_ne_zero (fun h => hv (SimpleGraph.Connected.dist_eq_zero_iff hconn |>.mp h).symm)

omit [Fintype V] in
include hconn in
/-- In the connected graph `hconn`, a vertex at distance `0` from `r` is `r` itself. -/
theorem eq_of_dist_zero (v : V) (h : H.dist r v = 0) : v = r :=
  (SimpleGraph.Connected.dist_eq_zero_iff hconn |>.mp h).symm

/-- The descendants of `v` in the BFS tree. -/
def desc (v : V) : Finset V :=
  Finset.univ.filter (fun x => H.dist r v ≤ H.dist r x ∧
    (bpar hconn r)^[H.dist r x - H.dist r v] x = v)

/-- Membership in the descendant set `desc hconn r v` unfolds to the definition: `x` is at
least as far from `r` as `v`, and iterating `bpar` `H.dist r x - H.dist r v` times from `x`
reaches `v`. -/
theorem mem_desc {v x : V} : x ∈ desc hconn r v ↔
    H.dist r v ≤ H.dist r x ∧ (bpar hconn r)^[H.dist r x - H.dist r v] x = v := by
  simp [desc]

/-- Every vertex is a descendant of itself in the BFS tree: `v ∈ desc hconn r v`. -/
theorem self_desc (v : V) : v ∈ desc hconn r v := by
  rw [mem_desc]; simp

omit [Fintype V] in
/-- If `u ≠ r` and `bpar hconn r u = v`, then `u` is one step farther from `r` than its
BFS parent `v`: `H.dist r u = H.dist r v + 1`. The hypothesis `hu` gives positivity of
`H.dist r u`, so the truncated subtraction in `bpar_dist` can be undone. -/
theorem dist_child {u v : V} (hu : u ≠ r) (h : bpar hconn r u = v) :
    H.dist r u = H.dist r v + 1 := by
  have := bpar_dist hconn r u
  rw [h] at this
  have := dist_pos hconn r u hu
  omega

/-- Descendants are upward-closed along a parent edge: if `u ≠ r`, `bpar hconn r u = v`
and `x ∈ desc hconn r u`, then `x ∈ desc hconn r v`. -/
theorem desc_mono {u v x : V} (hu : u ≠ r) (h : bpar hconn r u = v) (hx : x ∈ desc hconn r u) :
    x ∈ desc hconn r v := by
  rw [mem_desc] at hx ⊢
  have hd := dist_child hconn r hu h
  refine ⟨by omega, ?_⟩
  rw [show H.dist r x - H.dist r v = (H.dist r x - H.dist r u) + 1 by omega,
    Function.iterate_succ_apply', hx.2, h]

/-- A descendant `x` of `v` with `x ≠ v` lies in the descendant set of an intermediate
BFS child `u` of `v`: there is `u ≠ r` with `bpar hconn r u = v` and `x ∈ desc hconn r u`,
namely the vertex reached by iterating `bpar` from `x` until one step below `v`. -/
theorem desc_step {v x : V} (hx : x ∈ desc hconn r v) (hxv : x ≠ v) :
    ∃ u, u ≠ r ∧ bpar hconn r u = v ∧ x ∈ desc hconn r u := by
  rw [mem_desc] at hx
  have hk : 1 ≤ H.dist r x - H.dist r v := by
    by_contra hc
    apply hxv
    have h0 : H.dist r x - H.dist r v = 0 := by omega
    rw [h0] at hx
    exact hx.2
  refine ⟨(bpar hconn r)^[H.dist r x - H.dist r v - 1] x, ?_, ?_, ?_⟩
  · intro he
    have := iter_dist hconn r (H.dist r x - H.dist r v - 1) x
    rw [he, SimpleGraph.dist_self] at this
    omega
  · rw [← Function.iterate_succ_apply' (bpar hconn r),
      show (H.dist r x - H.dist r v - 1).succ = H.dist r x - H.dist r v by omega]
    exact hx.2
  · rw [mem_desc, iter_dist]
    refine ⟨by omega, ?_⟩
    congr 1
    omega

/-- Descendant sets at the same distance from `r` are disjoint: if `u₁` and `u₂` are at the
same distance `H.dist r u₁ = H.dist r u₂` (hypothesis `hd`) and `x` is a descendant of both,
then `u₁ = u₂`. Iterating `bpar` from `x` by the common distance difference reaches both
`u₁` and `u₂`, so they must coincide. -/
theorem desc_disj {u₁ u₂ x : V} (hd : H.dist r u₁ = H.dist r u₂) (h₁ : x ∈ desc hconn r u₁)
    (h₂ : x ∈ desc hconn r u₂) : u₁ = u₂ := by
  rw [mem_desc] at h₁ h₂
  rw [← h₁.2, ← h₂.2, hd]

/-- The BFS children of `v`. -/
def bch (v : V) : Finset V := Finset.univ.filter (fun u => u ≠ r ∧ bpar hconn r u = v)

/-- Membership in the BFS-children set `bch hconn r v` unfolds to its definition: `u` is a
child of `v` exactly when `u ≠ r` and its BFS parent is `v` (`bpar hconn r u = v`). -/
theorem mem_bch {v u : V} : u ∈ bch hconn r v ↔ u ≠ r ∧ bpar hconn r u = v := by
  simp [bch]

/-- The descendant set `desc hconn r v` is `v` together with the descendant sets of its BFS
children: a descendant `x ≠ v` lies in `desc hconn r u` for a child `u ∈ bch hconn r v`
(`desc_step`), and descendants of a child are descendants of `v` (`desc_mono`). -/
theorem desc_eq (v : V) :
    desc hconn r v = insert v ((bch hconn r v).biUnion (desc hconn r)) := by
  ext x
  rw [Finset.mem_insert, Finset.mem_biUnion]
  constructor
  · intro hx
    by_cases hxv : x = v
    · exact Or.inl hxv
    · obtain ⟨u, hu, hb, hxu⟩ := desc_step hconn r hx hxv
      exact Or.inr ⟨u, (mem_bch hconn r).mpr ⟨hu, hb⟩, hxu⟩
  · rintro (rfl | ⟨u, hu, hxu⟩)
    · exact self_desc hconn r x
    · rw [mem_bch] at hu
      exact desc_mono hconn r hu.1 hu.2 hxu

/-- The cardinality of `desc hconn r v` counts `v` itself plus the descendant sets of its BFS
children. The children's descendant sets are pairwise disjoint (`desc_disj`, since distinct
children of `v` are at the same distance from `r`), and `v` belongs to none of them, as a child
is one step farther from `r` than `v`. -/
theorem card_desc (v : V) :
    (desc hconn r v).card = 1 + ∑ u ∈ bch hconn r v, (desc hconn r u).card := by
  rw [desc_eq hconn r v, Finset.card_insert_of_notMem, Finset.card_biUnion]
  · omega
  · intro u₁ h₁ u₂ h₂ hne
    show Disjoint (desc hconn r u₁) (desc hconn r u₂)
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [Finset.mem_coe, mem_bch] at h₁ h₂
    apply hne
    apply desc_disj hconn r _ hx₁ hx₂
    rw [dist_child hconn r h₁.1 h₁.2, dist_child hconn r h₂.1 h₂.2]
  · rw [Finset.mem_biUnion]
    rintro ⟨u, hu, hvu⟩
    rw [mem_bch] at hu
    rw [mem_desc] at hvu
    have := dist_child hconn r hu.1 hu.2
    omega

/-- Every vertex `x` is a descendant of the root `r`: `H.dist r r = 0 ≤ H.dist r x`, and
iterating `bpar` `H.dist r x` times from `x` reaches distance `0` from `r`, hence `r` itself
(connectivity `hconn`). -/
theorem desc_root (x : V) : x ∈ desc hconn r r := by
  rw [mem_desc, SimpleGraph.dist_self, Nat.sub_zero]
  refine ⟨Nat.zero_le _, ?_⟩
  apply eq_of_dist_zero hconn r
  rw [iter_dist]
  omega

variable (r₁ : V) (hr₁ : H.Adj r r₁)

/-- The parent map: the BFS parent, and `r₁` at the root. -/
def tpar (v : V) : V := if v = r then r₁ else bpar hconn r v

/-- The subtrees. -/
def tS (v : V) : Finset V := if v = r then desc hconn r r \ desc hconn r r₁ else desc hconn r v

include hr₁

omit [Fintype V] in
/-- The neighbour `r₁` of `r` (hypothesis `hr₁ : H.Adj r r₁`) is not `r` itself, since
adjacency in a simple graph is irreflexive. -/
theorem r₁_ne : r₁ ≠ r := fun h => hr₁.ne h.symm

omit [Fintype V] in
/-- The BFS parent of the root's neighbour `r₁` (hypothesis `hr₁ : H.Adj r r₁`, so
`H.dist r r₁ = 1`) is the root `r`: `bpar` moves one step closer to `r`, reaching distance
`0`, and only `r` is at distance `0` from itself (connectivity `hconn`). -/
theorem bpar_r₁ : bpar hconn r r₁ = r := by
  apply eq_of_dist_zero hconn r
  rw [bpar_dist, SimpleGraph.dist_eq_one_iff_adj.mpr hr₁]

/-- Being a child of `v` in the modified tree `tpar` is being a BFS child of `v` other than
`r₁`. The parent map `tpar` agrees with `bpar` except at the root, where it sends `r` to
`r₁`; `r₁` itself is a BFS child of `r`, but it is excluded here because `r₁` is the root's
parent in `tpar`, not a child. Uses `hr₁ : H.Adj r r₁` via `r₁_ne` and `bpar_r₁`. -/
theorem isChild_iff (v u : V) :
    IsChild (tpar hconn r r₁) v u ↔ u ∈ (bch hconn r v).erase r₁ := by
  have hne := r₁_ne r r₁ hr₁
  have hb := bpar_r₁ hconn r r₁ hr₁
  rw [Finset.mem_erase, mem_bch]
  unfold IsChild tpar
  constructor
  · rintro ⟨h1, h2⟩
    by_cases hu : u = r
    · subst hu
      rw [ite_eq_left rfl] at h1
      subst h1
      rw [ite_eq_right hne, hb] at h2
      exact absurd rfl h2
    · rw [ite_eq_right hu] at h1
      refine ⟨?_, hu, h1⟩
      rintro rfl
      rw [hb] at h1
      subst h1
      rw [ite_eq_left rfl] at h2
      exact h2 rfl
  · rintro ⟨h1, h2, h3⟩
    rw [ite_eq_right h2]
    refine ⟨h3, ?_⟩
    by_cases hv : v = r
    · rw [ite_eq_left hv]; exact h1
    · rw [ite_eq_right hv]
      intro he
      have d1 := dist_child hconn r h2 h3
      have d2 := bpar_dist hconn r v
      rw [← he] at d2
      omega

omit hr₁ in
/-- Away from the root, the subtree `tS hconn r r₁ u` is just the BFS descendant set
`desc hconn r u`: the only special case in the definition of `tS` is `u = r`, where `tS`
removes the descendant set of `r₁`. The hypothesis `hu : u ≠ r` selects the other branch. -/
theorem tS_of_ne (u : V) (hu : u ≠ r) : tS hconn r r₁ u = desc hconn r u := by
  unfold tS; rw [ite_eq_right hu]

/-- **The BFS spanning tree is a tree certificate.** -/
def bfsCert : TreeCert H (tpar hconn r r₁) where
  adj v := by
    unfold tpar
    split
    · rename_i h; subst h; exact hr₁
    · rename_i h; exact bpar_adj hconn r v h
  r := r
  root := by
    unfold tpar
    rw [ite_eq_left rfl, ite_eq_right (r₁_ne r r₁ hr₁), bpar_r₁ hconn r r₁ hr₁]
  S := tS hconn r r₁
  self_mem v := by
    unfold tS
    split
    · rename_i h
      subst h
      rw [Finset.mem_sdiff, mem_desc, mem_desc]
      refine ⟨⟨le_rfl, by simp⟩, fun h => ?_⟩
      rw [SimpleGraph.dist_self, SimpleGraph.dist_eq_one_iff_adj.mpr hr₁] at h
      omega
    · exact self_desc hconn r v
  cover v x hx := by
    by_cases hxv : x = v
    · exact Or.inl hxv
    right
    have hxd : x ∈ desc hconn r v := by
      unfold tS at hx
      split at hx
      · rename_i h; subst h; exact (Finset.mem_sdiff.mp hx).1
      · exact hx
    obtain ⟨u, hu, hb, hxu⟩ := desc_step hconn r hxd hxv
    refine ⟨u, ?_, by rw [tS_of_ne hconn r r₁ u hu]; exact hxu⟩
    rw [isChild_iff hconn r r₁ hr₁, Finset.mem_erase, mem_bch]
    refine ⟨?_, hu, hb⟩
    intro hur
    rw [hur] at hb hxu
    unfold tS at hx
    split at hx
    · exact (Finset.mem_sdiff.mp hx).2 hxu
    · rename_i h
      rw [bpar_r₁ hconn r r₁ hr₁] at hb
      exact h hb.symm
  card_le v := by
    have hch : children (tpar hconn r r₁) v = (bch hconn r v).erase r₁ := by
      ext u; rw [mem_children, isChild_iff hconn r r₁ hr₁]
    rw [hch]
    have hsum : ∑ u ∈ (bch hconn r v).erase r₁, (tS hconn r r₁ u).card =
        ∑ u ∈ (bch hconn r v).erase r₁, (desc hconn r u).card := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [Finset.mem_erase, mem_bch] at hu
      rw [tS_of_ne hconn r r₁ u hu.2.1]
    rw [hsum]
    by_cases hv : v = r
    · rw [hv]
      have hin : r₁ ∈ bch hconn r r := (mem_bch hconn r).mpr ⟨r₁_ne r r₁ hr₁, bpar_r₁ hconn r r₁ hr₁⟩
      have h1 := Finset.add_sum_erase (bch hconn r r) (fun u => (desc hconn r u).card) hin
      have h2 := card_desc hconn r r
      have hsub : desc hconn r r₁ ⊆ desc hconn r r := fun x _ => desc_root hconn r x
      have h3 := Finset.card_sdiff_add_card_eq_card hsub
      unfold tS
      rw [ite_eq_left rfl]
      omega
    · have hnot : r₁ ∉ bch hconn r v := by
        rw [mem_bch]
        rintro ⟨-, h⟩
        rw [bpar_r₁ hconn r r₁ hr₁] at h
        exact hv h.symm
      rw [Finset.erase_eq_of_notMem hnot, tS_of_ne hconn r r₁ v hv, card_desc hconn r v]
  root_cover x := by
    have hp : tpar hconn r r₁ r = r₁ := by unfold tpar; rw [ite_eq_left rfl]
    rw [hp, tS_of_ne hconn r r₁ r₁ (r₁_ne r r₁ hr₁)]
    by_cases hx : x ∈ desc hconn r r₁
    · exact Or.inr hx
    · left
      unfold tS
      rw [ite_eq_left rfl, Finset.mem_sdiff]
      exact ⟨desc_root hconn r x, hx⟩
  root_card := by
    have hp : tpar hconn r r₁ r = r₁ := by unfold tpar; rw [ite_eq_left rfl]
    rw [hp, tS_of_ne hconn r r₁ r₁ (r₁_ne r r₁ hr₁)]
    unfold tS
    rw [ite_eq_left rfl]
    have hsub : desc hconn r r₁ ⊆ desc hconn r r := fun x _ => desc_root hconn r x
    rw [Finset.card_sdiff_add_card_eq_card hsub]
    exact Finset.card_le_univ _

end BFS

/-- **Every connected graph with two nodes has a tree certificate.** -/
theorem exists_cert {V : Type*} [Fintype V] {H : SimpleGraph V} (hconn : H.Connected)
    (r v : V) (hv : v ≠ r) : ∃ par : V → V, Nonempty (TreeCert H par) := by
  obtain ⟨p, -⟩ := hconn.exists_walk_length_eq_dist r v
  cases p with
  | nil => exact absurd rfl hv
  | cons h q =>
    rename_i r₁
    exact ⟨_, ⟨bfsCert hconn r r₁ h⟩⟩


/-- The designer's labelling has at most `D` ports per node: the neighbours of `v` are reached
through the valid ports of the adversary's port graph. -/
theorem nbrs_card_le (w : GraphAgentInstance) (v : Fin w.n) : (nbrs w.H v).card ≤ w.D := by
  have hsub : nbrs w.H v ⊆
      (Finset.univ.filter (fun p : Fin w.D => p.val < w.G.degree v)).image (w.G.nbr v) := by
    intro u hu
    obtain ⟨p, hp, rfl⟩ := (w.compat v u).mp ((mem_nbrs w.H).mp hu)
    exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, rfl⟩
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_image_le (s := Finset.univ.filter (fun p : Fin w.D => p.val < w.G.degree v))
    (f := w.G.nbr v)
  have h3 : (Finset.univ.filter (fun p : Fin w.D => p.val < w.G.degree v)).card ≤ w.G.degree v := by
    have := Finset.card_le_card_of_injOn (fun p : Fin w.D => p.val)
      (s := Finset.univ.filter (fun p : Fin w.D => p.val < w.G.degree v))
      (t := Finset.range (w.G.degree v))
      (fun p hp => by
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hp
        simpa using hp)
      (fun p _ q _ h => Fin.ext h)
    simpa using this
  have h4 := w.G.degree_le v
  omega

end MobilityMatters.Survey.Exploration.DesignerPortsIlcinkas
