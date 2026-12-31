module

public import MobilityMatters.Assemble.GraphAgents.Core
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Ids.Unique
public import MobilityMatters.Assemble.CollaborativeExplorationCore
public import Mathlib.Data.List.GetD

@[expose] public section

/-!
# Collaborative exploration, `tree_n_agents`: trees given by a parent array (subtask of hub task 471)

The adversary of [Disser2020General] Lemma 4.1 (pp.6-9; Thm 2.5 p.10 takes `L = 1`) builds a
tree in stages, attaching new leaves below chosen nodes.  This file turns a **parent array**
`par : ℕ → ℕ` on the nodes `0, …, N - 1` (root `0`, `par x < x` for `1 ≤ x < N`) into a
`GraphAgentInstance` with port degree bound `D = n`, a team of `n` agents all at the root,
agent labels `0, …, n - 1` and visible node labels (the node's index).

Ports at a node `v`: at a non-root node port `0` leads to the parent and port `j + 1` to the
`j`-th child (children in increasing index order); at the root port `j` leads to the `j`-th
child.  An invalid port (`p ≥` degree) leads back to `v`, its reverse port is `p`.

## Status ([Disser2020General] Sect. 3, Lemma 4.1 pp.6-9, the revealer's parent-array trees; hub task 474)

| source | Lean name | status |
|---|---|---|
| port-graph axioms of the parent-array tree | `ptDeg_le`, `ptNbr_lt`, `ptNbr_inj`, `ptRev_lt`, `ptRev_valid`, `ptRev_spec` | PROVED |
| the simple graph and the port graph agree | `ptCompat` | PROVED |
| the tree is a tree (connected, `N - 1` edges) | `ptH_isTree` | PROVED |
| distance from the root is the level; depth is the largest level | `ptInst_dist`, `ptInst_depth` | PROVED |
| the reveal chain's initial configuration (the `unique` identifiers' labels) | `revealInitialConf` | DEFINED |

Standard axioms only.  This file names no generated model and no family goal: the admission of the
instance by the variant (`ptInst_ok`) and the parts `parts_reveal` live above the technique layer, in
`Survey/CollaborativeExploration/TreeNAgents/ParentTree.lean` and `Assemble/ParentTreeRevealParts.lean`
(hub tasks 4643, 4834).
-/

namespace MobilityMatters.Survey.CollaborativeExploration.TreeNAgentsParentTree

open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents

/-- The initial configuration the reveal chain runs from: every agent on its start node, with the
memory `initLight`, the label that the `unique` identifiers make visible
(`Assumptions.Model.Ids.Unique.meaning`), and the state `init`.  It is `Parts.initialConf` read for
parts whose identifier meaning is `Ids.Unique.meaning` (that reading uses no other part), so it needs
neither the composed parts nor a family goal.  The parts `parts_reveal` of the variant
`tree_n_agents` moved to `Assemble/ParentTreeRevealParts.lean` (hub task 4834), where
`parts_reveal_initialConf : parts_reveal.initialConf = revealInitialConf` holds by `rfl`. -/
def revealInitialConf (w : GraphAgentInstance) (p : GraphAgentProgram) (h : p.agents = w.team) :
    MobilityMatters.Common.Configuration (graphAgentSystem w p) p.stateType :=
  fun i =>
    let m := p.initLight w.D
    ((w.start (Fin.cast h i),
      ⟨m.mem, MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Ids.Unique.meaning.visible w
        (Fin.cast h i), m.reg⟩), p.init)

/-- A parent array on the nodes `0, …, N - 1`: every non-root node has a smaller parent. -/
def ParentOk (N : ℕ) (par : ℕ → ℕ) : Prop := ∀ x, 1 ≤ x → x < N → par x < x

/-- The children of `v`, in increasing order. -/
def kids (N : ℕ) (par : ℕ → ℕ) (v : ℕ) : List ℕ :=
  (List.range N).filter (fun x => decide (1 ≤ x ∧ par x = v))

/-- The degree of `v`: its children, and its parent unless `v` is the root. -/
def ptDeg (N : ℕ) (par : ℕ → ℕ) (v : ℕ) : ℕ :=
  (kids N par v).length + (if v = 0 then 0 else 1)

/-- The neighbour of `v` behind the port `p` (`v` itself for an invalid port). -/
def ptNbr (N : ℕ) (par : ℕ → ℕ) (v p : ℕ) : ℕ :=
  if v = 0 then (kids N par v).getD p v
  else if p = 0 then par v else (kids N par v).getD (p - 1) v

/-- The port of `ptNbr v p` that leads back to `v` (`p` for an invalid port). -/
def ptRev (N : ℕ) (par : ℕ → ℕ) (v p : ℕ) : ℕ :=
  if p < ptDeg N par v then
    (if v ≠ 0 ∧ p = 0 then
      (kids N par (par v)).idxOf v + (if par v = 0 then 0 else 1)
    else 0)
  else p

/-- The level (depth) of a node: the number of parent steps to the root. -/
def lvl (par : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | v + 1 => if h : par (v + 1) < v + 1 then lvl par (par (v + 1)) + 1 else 0
termination_by v => v
decreasing_by exact h

/-- Membership in `kids`. -/
theorem kids_mem {N : ℕ} {par : ℕ → ℕ} {v x : ℕ} :
    x ∈ kids N par v ↔ x < N ∧ 1 ≤ x ∧ par x = v := by
  simp [kids]

/-- The list of children of `v` has no repeated entries (it filters `List.range N`). -/
theorem kids_nodup (N : ℕ) (par : ℕ → ℕ) (v : ℕ) : (kids N par v).Nodup :=
  List.nodup_range.filter _

/-- For a parent array (`ParentOk N par`), every child `x` of `v` satisfies `v < x` and `x < N`. -/
theorem lt_of_mem_kids {N : ℕ} {par : ℕ → ℕ} (hpar : ParentOk N par) {v x : ℕ}
    (hx : x ∈ kids N par v) : v < x ∧ x < N := by
  obtain ⟨h1, h2, h3⟩ := kids_mem.1 hx
  exact ⟨h3 ▸ hpar x h2 h1, h1⟩

/-- For a parent array, `v` has at most `N - (v + 1)` children, since they are distinct nodes in `(v, N)`. -/
theorem kids_length_le {N : ℕ} {par : ℕ → ℕ} (hpar : ParentOk N par) (v : ℕ) :
    (kids N par v).length ≤ N - (v + 1) := by
  rw [← List.toFinset_card_of_nodup (kids_nodup N par v)]
  calc (kids N par v).toFinset.card ≤ (Finset.Ioo v N).card := by
        apply Finset.card_le_card
        intro x hx
        rw [List.mem_toFinset] at hx
        obtain ⟨h1, h2⟩ := lt_of_mem_kids hpar hx
        exact Finset.mem_Ioo.2 ⟨h1, h2⟩
    _ = N - (v + 1) := by rw [Nat.card_Ioo]; omega

/-- `l.getD p d` is either an element of `l` or the default `d`. -/
theorem getD_mem_or {l : List ℕ} {p d : ℕ} : l.getD p d ∈ l ∨ l.getD p d = d := by
  by_cases h : p < l.length
  · left; rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h
  · right; exact List.getD_eq_default _ _ (by omega)

/-- For `v < N`, `v ≠ 0`, the index of `v` among the children of its parent is below the number of those children. -/
theorem idxOf_kids_lt {N : ℕ} {par : ℕ → ℕ} {v : ℕ} (hv : v < N)
    (h0 : v ≠ 0) : (kids N par (par v)).idxOf v < (kids N par (par v)).length :=
  List.idxOf_lt_length_of_mem (kids_mem.2 ⟨hv, by omega, rfl⟩)

/-- For a valid port `p < ptDeg N par v` that is not the parent port (not `v ≠ 0 ∧ p = 0`), the neighbour `ptNbr N par v p` is a child of `v`. -/
theorem ptNbr_mem_kids {N : ℕ} {par : ℕ → ℕ} {v p : ℕ} (hp : p < ptDeg N par v)
    (hc : ¬ (v ≠ 0 ∧ p = 0)) : ptNbr N par v p ∈ kids N par v := by
  unfold ptDeg at hp
  unfold ptNbr
  by_cases h0 : v = 0
  · rw [ite_eq_left h0] at hp ⊢
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact List.getElem_mem _
  · rw [ite_eq_right h0] at hp ⊢
    have hp0 : p ≠ 0 := fun h => hc ⟨h0, h⟩
    simp only [ite_eq_right hp0]
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact List.getElem_mem _

/-- At a non-root node `v`, port `0` leads to the parent `par v`. -/
theorem ptNbr_parent {N : ℕ} {par : ℕ → ℕ} {v : ℕ} (h0 : v ≠ 0) :
    ptNbr N par v 0 = par v := by
  simp [ptNbr, h0]

/-- The root has level `0`. -/
theorem lvl_zero (par : ℕ → ℕ) : lvl par 0 = 0 := by
  rw [lvl]

/-- For `1 ≤ x` with `par x < x`, the level of `x` is one more than the level of its parent. -/
theorem lvl_of_lt {par : ℕ → ℕ} {x : ℕ} (hx : 1 ≤ x) (h : par x < x) :
    lvl par x = lvl par (par x) + 1 := by
  obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
  rw [lvl, dite_eq_left h]

/-- Port-graph axiom: for a parent array with `N ≤ n` and `v < N`, the degree of `v` is at most the port bound `n`. -/
theorem ptDeg_le {N n : ℕ} {par : ℕ → ℕ} (hpar : ParentOk N par) (hNn : N ≤ n) {v : ℕ}
    (hv : v < N) : ptDeg N par v ≤ n := by
  have := kids_length_le hpar v
  unfold ptDeg
  split_ifs <;> omega

/-- Port-graph axiom: for `v < N`, every port (valid or not) leads to a node below `N`. -/
theorem ptNbr_lt {N : ℕ} {par : ℕ → ℕ} (hpar : ParentOk N par) {v : ℕ} (hv : v < N) (p : ℕ) :
    ptNbr N par v p < N := by
  unfold ptNbr
  split_ifs with h0 hp
  · rcases getD_mem_or (l := kids N par v) (p := p) (d := v) with h | h
    · exact (lt_of_mem_kids hpar h).2
    · rw [h]; exact hv
  · exact lt_trans (hpar v (by omega) hv) hv
  · rcases getD_mem_or (l := kids N par v) (p := p - 1) (d := v) with h | h
    · exact (lt_of_mem_kids hpar h).2
    · rw [h]; exact hv

/-- Port-graph axiom: two distinct valid ports of `v < N` lead to distinct neighbours. -/
theorem ptNbr_inj {N : ℕ} {par : ℕ → ℕ} (hpar : ParentOk N par) {v p q : ℕ} (hv : v < N)
    (hp : p < ptDeg N par v) (hq : q < ptDeg N par v) (hpq : p ≠ q) :
    ptNbr N par v p ≠ ptNbr N par v q := by
  intro h
  have hnd := kids_nodup N par v
  unfold ptDeg at hp hq
  unfold ptNbr at h
  by_cases h0 : v = 0
  · simp only [ite_eq_left h0] at hp hq h
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at h
    exact hpq ((List.Nodup.getElem_inj_iff hnd).1 h)
  · simp only [ite_eq_right h0] at hp hq h
    have hpv := hpar v (by omega) hv
    by_cases hp0 : p = 0
    · by_cases hq0 : q = 0
      · exact hpq (hp0.trans hq0.symm)
      · simp only [ite_eq_left hp0, ite_eq_right hq0] at h
        rw [List.getD_eq_getElem _ _ (by omega)] at h
        have := (lt_of_mem_kids hpar (List.getElem_mem (l := kids N par v) (by omega : q - 1 < _))).1
        omega
    · by_cases hq0 : q = 0
      · simp only [ite_eq_right hp0, ite_eq_left hq0] at h
        rw [List.getD_eq_getElem _ _ (by omega)] at h
        have := (lt_of_mem_kids hpar (List.getElem_mem (l := kids N par v) (by omega : p - 1 < _))).1
        omega
      · simp only [ite_eq_right hp0, ite_eq_right hq0] at h
        rw [List.getD_eq_getElem _ _ (by omega),
          List.getD_eq_getElem _ _ (by omega)] at h
        have := (List.Nodup.getElem_inj_iff hnd).1 h
        omega

/-- Port-graph axiom: for `N ≤ n`, `v < N` and `p < n`, the reverse port `ptRev N par v p` is below the port bound `n`. -/
theorem ptRev_lt {N n : ℕ} {par : ℕ → ℕ} (hpar : ParentOk N par) (hNn : N ≤ n) {v p : ℕ}
    (hv : v < N) (hp : p < n) : ptRev N par v p < n := by
  unfold ptRev
  by_cases h1 : p < ptDeg N par v
  · simp only [ite_eq_left h1]
    by_cases h2 : v ≠ 0 ∧ p = 0
    · simp only [ite_eq_left h2]
      have hpv := hpar v (Nat.pos_of_ne_zero h2.1) hv
      have hidx := idxOf_kids_lt (par := par) hv h2.1
      have hd := ptDeg_le hpar hNn (lt_trans hpv hv)
      unfold ptDeg at hd
      by_cases h3 : par v = 0
      · simp only [ite_eq_left h3] at hd ⊢
        omega
      · simp only [ite_eq_right h3] at hd ⊢
        omega
    · simp only [ite_eq_right h2]
      omega
  · simp only [ite_eq_right h1]
    exact hp

/-- Port-graph axiom: for a valid port `p` of `v`, the reverse port is a valid port (below the degree) of the neighbour `ptNbr N par v p`. -/
theorem ptRev_valid {N : ℕ} {par : ℕ → ℕ} (hpar : ParentOk N par) {v p : ℕ} (hv : v < N)
    (hp : p < ptDeg N par v) : ptRev N par v p < ptDeg N par (ptNbr N par v p) := by
  unfold ptRev
  simp only [ite_eq_left hp]
  by_cases hc : v ≠ 0 ∧ p = 0
  · rw [ite_eq_left hc]
    obtain ⟨h0, rfl⟩ := hc
    rw [ptNbr_parent h0]
    have hidx := idxOf_kids_lt (par := par) hv h0
    unfold ptDeg
    split_ifs <;> omega
  · rw [ite_eq_right hc]
    have := (lt_of_mem_kids hpar (ptNbr_mem_kids hp hc)).1
    unfold ptDeg
    simp only [ite_eq_right (show ¬ ptNbr N par v p = 0 by omega)]
    omega

/-- Port-graph axiom: for a valid port `p` of `v`, following the reverse port from the neighbour leads back to `v`. -/
theorem ptRev_spec {N : ℕ} {par : ℕ → ℕ} (hpar : ParentOk N par) {v p : ℕ} (hv : v < N)
    (hp : p < ptDeg N par v) : ptNbr N par (ptNbr N par v p) (ptRev N par v p) = v := by
  unfold ptRev
  simp only [ite_eq_left hp]
  by_cases hc : v ≠ 0 ∧ p = 0
  · rw [ite_eq_left hc]
    obtain ⟨h0, rfl⟩ := hc
    rw [ptNbr_parent h0]
    have hidx := idxOf_kids_lt (par := par) hv h0
    unfold ptNbr
    by_cases hw : par v = 0
    · simp only [ite_eq_left hw, Nat.add_zero]
      rw [List.getD_eq_getElem _ _ hidx, List.getElem_idxOf]
    · simp only [ite_eq_right hw, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
      rw [List.getD_eq_getElem _ _ hidx, List.getElem_idxOf]
  · rw [ite_eq_right hc]
    have hm := ptNbr_mem_kids hp hc
    obtain ⟨-, h1, h2⟩ := kids_mem.1 hm
    rw [ptNbr_parent (by omega), h2]

/-- The port-labelled tree, with port bound `n`. -/
def ptGraph (n N : ℕ) (par : ℕ → ℕ) (hpar : ParentOk N par) (hNn : N ≤ n) :
    PortGraph (Fin N) n where
  degree v := ptDeg N par v.val
  degree_le v := ptDeg_le hpar hNn v.isLt
  nbr v p := ⟨ptNbr N par v.val p.val, ptNbr_lt hpar v.isLt p.val⟩
  nbr_inj v _ _ hp hq hpq h :=
    ptNbr_inj hpar v.isLt hp hq (fun e => hpq (Fin.ext e)) (congrArg Fin.val h)
  rev v p := ⟨ptRev N par v.val p.val, ptRev_lt hpar hNn v.isLt p.isLt⟩
  rev_valid v _ hp := ptRev_valid hpar v.isLt hp
  rev_spec v _ hp := Fin.ext (ptRev_spec hpar v.isLt hp)

/-- The underlying simple graph: the edges between a non-root node and its parent. -/
def ptH (N : ℕ) (par : ℕ → ℕ) : SimpleGraph (Fin N) :=
  SimpleGraph.fromRel (fun a b : Fin N => 1 ≤ a.val ∧ par a.val = b.val)

/-- The adjacency of `ptH` is decidable. -/
abbrev ptH_decAdj (N : ℕ) (par : ℕ → ℕ) : DecidableRel (ptH N par).Adj := fun a b =>
  decidable_of_iff (a ≠ b ∧ ((1 ≤ a.val ∧ par a.val = b.val) ∨ (1 ≤ b.val ∧ par b.val = a.val)))
    (SimpleGraph.fromRel_adj (fun a b : Fin N => 1 ≤ a.val ∧ par a.val = b.val) a b).symm

/-- The simple graph `ptH` and the port graph `ptGraph` agree: `a` and `b` are adjacent in `ptH` iff some valid port of `a` leads to `b`. -/
theorem ptCompat (n N : ℕ) (par : ℕ → ℕ) (hpar : ParentOk N par) (hNn : N ≤ n)
    (a b : Fin N) :
    (ptH N par).Adj a b ↔
      ∃ p : Fin n, p.val < (ptGraph n N par hpar hNn).degree a ∧
        (ptGraph n N par hpar hNn).nbr a p = b := by
  simp only [ptH, SimpleGraph.fromRel_adj, ptGraph, Fin.ext_iff]
  constructor
  · rintro ⟨hne, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · have ha := a.isLt
      refine ⟨⟨0, by omega⟩, ?_, ?_⟩
      · show 0 < ptDeg N par a.val
        unfold ptDeg
        simp only [ite_eq_right (show ¬ a.val = 0 by omega)]
        omega
      · show ptNbr N par a.val 0 = b.val
        rw [ptNbr_parent (by omega), h2]
    · have hmem : b.val ∈ kids N par a.val := kids_mem.2 ⟨b.isLt, h1, h2⟩
      have hidx := List.idxOf_lt_length_of_mem hmem
      have hd := ptDeg_le hpar hNn a.isLt
      refine ⟨⟨(kids N par a.val).idxOf b.val + (if a.val = 0 then 0 else 1), ?_⟩, ?_, ?_⟩
      · unfold ptDeg at hd
        by_cases h0 : a.val = 0
        · simp only [ite_eq_left h0] at hd ⊢
          omega
        · simp only [ite_eq_right h0] at hd ⊢
          omega
      · show _ < ptDeg N par a.val
        unfold ptDeg
        by_cases h0 : a.val = 0
        · simp only [ite_eq_left h0]
          omega
        · simp only [ite_eq_right h0]
          omega
      · show ptNbr N par a.val _ = b.val
        unfold ptNbr
        by_cases h0 : a.val = 0
        · simp only [ite_eq_left h0, Nat.add_zero]
          rw [List.getD_eq_getElem _ _ hidx, List.getElem_idxOf]
        · simp only [ite_eq_right h0, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
          rw [List.getD_eq_getElem _ _ hidx, List.getElem_idxOf]
  · rintro ⟨p, hp, he⟩
    have hp' : p.val < ptDeg N par a.val := hp
    have he' : ptNbr N par a.val p.val = b.val := he
    by_cases hc : a.val ≠ 0 ∧ p.val = 0
    · rw [hc.2, ptNbr_parent hc.1] at he'
      have := hpar a.val (by omega) a.isLt
      exact ⟨by omega, Or.inl ⟨by omega, he'⟩⟩
    · have hm := ptNbr_mem_kids hp' hc
      rw [he'] at hm
      obtain ⟨-, h1, h2⟩ := kids_mem.1 hm
      have := (lt_of_mem_kids hpar hm).1
      exact ⟨by omega, Or.inr ⟨h1, h2⟩⟩

/-- A non-root node `x < N` is adjacent in `ptH` to its parent `par x`. -/
theorem ptH_adj_parent {N : ℕ} {par : ℕ → ℕ} (hpar : ParentOk N par) {x : ℕ} (hx : x < N)
    (h1 : 1 ≤ x) :
    (ptH N par).Adj ⟨x, hx⟩ ⟨par x, lt_trans (hpar x h1 hx) hx⟩ := by
  have := hpar x h1 hx
  rw [ptH, SimpleGraph.fromRel_adj]
  refine ⟨fun h => ?_, Or.inl ⟨h1, rfl⟩⟩
  have h' : x = par x := congrArg Fin.val h
  omega

/-- Every node `x < N` has a walk in `ptH` to the root `0` whose length is `lvl par x`. -/
theorem walk_to_root {N : ℕ} {par : ℕ → ℕ} (hpar : ParentOk N par) (hN : 1 ≤ N) :
    ∀ x (hx : x < N), ∃ w : (ptH N par).Walk ⟨x, hx⟩ ⟨0, hN⟩, w.length = lvl par x := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
  intro hx
  rcases Nat.eq_zero_or_pos x with rfl | hpos
  · exact ⟨SimpleGraph.Walk.nil, by rw [lvl_zero]; rfl⟩
  · have hp := hpar x hpos hx
    obtain ⟨w, hw⟩ := ih (par x) hp (lt_trans hp hx)
    exact ⟨SimpleGraph.Walk.cons (ptH_adj_parent hpar hx hpos) w,
      by rw [SimpleGraph.Walk.length_cons, hw, lvl_of_lt hpos hp]⟩

/-- Levels of adjacent nodes in `ptH` differ by at most one in this direction: `lvl b ≤ lvl a + 1`. -/
theorem lvl_adj {N : ℕ} {par : ℕ → ℕ} (hpar : ParentOk N par) {a b : Fin N}
    (h : (ptH N par).Adj a b) : lvl par b.val ≤ lvl par a.val + 1 := by
  simp only [ptH, SimpleGraph.fromRel_adj] at h
  rcases h.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [lvl_of_lt h1 (hpar _ h1 a.isLt), h2]; omega
  · rw [lvl_of_lt h1 (hpar _ h1 b.isLt), h2]

/-- A walk in `ptH` from `u` to `v` has length at least `lvl v - lvl u`, i.e. `lvl v ≤ lvl u + w.length`. -/
theorem lvl_walk {N : ℕ} {par : ℕ → ℕ} (hpar : ParentOk N par) {u v : Fin N}
    (w : (ptH N par).Walk u v) : lvl par v.val ≤ lvl par u.val + w.length := by
  induction w with
  | nil => simp
  | cons h p ih =>
    rw [SimpleGraph.Walk.length_cons]
    have := lvl_adj hpar h
    omega

/-- The graph distance in `ptH` from the root `0` to `v` equals the level `lvl par v`. -/
theorem ptH_dist {N : ℕ} {par : ℕ → ℕ} (hpar : ParentOk N par) (hN : 1 ≤ N) (v : Fin N) :
    (ptH N par).dist ⟨0, hN⟩ v = lvl par v.val := by
  obtain ⟨w, hw⟩ := walk_to_root hpar hN v.val v.isLt
  apply le_antisymm
  · have := SimpleGraph.dist_le w.reverse
    rw [SimpleGraph.Walk.length_reverse, hw] at this
    exact this
  · obtain ⟨p, hp⟩ := w.reverse.reachable.exists_walk_length_eq_dist
    have := lvl_walk hpar p
    rw [hp] at this
    simpa [lvl_zero] using this

/-- For `N ≥ 1` and a parent array, `ptH` is connected (every node reaches the root). -/
theorem ptH_connected {N : ℕ} {par : ℕ → ℕ} (hpar : ParentOk N par) (hN : 1 ≤ N) :
    (ptH N par).Connected := by
  have hr : ∀ v : Fin N, (ptH N par).Reachable v ⟨0, hN⟩ := fun v => by
    obtain ⟨w, -⟩ := walk_to_root hpar hN v.val v.isLt
    exact ⟨w⟩
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  exact ⟨fun u v => (hr u).trans (hr v).symm⟩

/-- For `N ≥ 1` and a parent array, `ptH` is a tree: connected, with `N - 1` edges (one per non-root node, to its parent). -/
theorem ptH_isTree {N : ℕ} {par : ℕ → ℕ} (hpar : ParentOk N par) (hN : 1 ≤ N) :
    (ptH N par).IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨ptH_connected hpar hN, ?_⟩
  have hpos : ∀ x : {x : Fin N // x ≠ ⟨0, hN⟩}, 1 ≤ x.1.val := fun x =>
    Nat.pos_of_ne_zero (fun h => x.2 (Fin.ext h))
  let f : {x : Fin N // x ≠ ⟨0, hN⟩} → (ptH N par).edgeSet := fun x =>
    ⟨s(x.1, ⟨par x.1.val, lt_trans (hpar _ (hpos x) x.1.isLt) x.1.isLt⟩),
      ptH_adj_parent hpar x.1.isLt (hpos x)⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y hxy
      have h := congrArg Subtype.val hxy
      simp only [f, Sym2.eq_iff, Fin.ext_iff] at h
      have hx := hpar _ (hpos x) x.1.isLt
      have hy := hpar _ (hpos y) y.1.isLt
      rcases h with ⟨h, -⟩ | ⟨h1, h2⟩
      · exact Subtype.ext (Fin.ext h)
      · omega
    · rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | h a b =>
        rw [SimpleGraph.mem_edgeSet] at he
        simp only [ptH, SimpleGraph.fromRel_adj] at he
        rcases he.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · refine ⟨⟨a, fun h => by rw [h] at h1; simp at h1⟩, Subtype.ext ?_⟩
          simp only [f]
          congr 1
          exact Fin.ext h2
        · refine ⟨⟨b, fun h => by rw [h] at h1; simp at h1⟩, Subtype.ext ?_⟩
          simp only [f]
          rw [Sym2.eq_swap]
          congr 1
          exact Fin.ext h2
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl, Fintype.card_subtype_eq, Nat.card_eq_fintype_card,
    Fintype.card_fin]
  omega

/-- The instance: the tree of the parent array, `n` agents at the root, labels `0, …, n - 1`,
visible node labels, port bound `n`. -/
noncomputable def ptInst (n N : ℕ) (par : ℕ → ℕ) (hpar : ParentOk N par) (hN : 1 ≤ N)
    (hNn : N ≤ n) : GraphAgentInstance where
  n := N
  D := n
  G := ptGraph n N par hpar hNn
  H := ptH N par
  hAdj := ptH_decAdj N par
  compat := ptCompat n N par hpar hNn
  team := n
  hteam := le_trans hN hNn
  start := fun _ => ⟨0, hN⟩
  labels := fun i => i.val
  blackHole := ⟨0, hN⟩
  goodCount := n
  hgoodCount := le_rfl
  weights := fun _ => 0
  treasure := ⟨0, hN⟩
  labelsVisible := true

/-- The distance from the root is the level. -/
theorem ptInst_dist (n N : ℕ) (par : ℕ → ℕ) (hpar : ParentOk N par) (hN : 1 ≤ N)
    (hNn : N ≤ n) (v : Fin N) :
    (ptInst n N par hpar hN hNn).H.dist ⟨0, hN⟩ v = lvl par v.val := by
  exact ptH_dist hpar hN v

/-- The depth of the instance is the largest level. -/
theorem ptInst_depth (n N : ℕ) (par : ℕ → ℕ) (hpar : ParentOk N par) (hN : 1 ≤ N)
    (hNn : N ≤ n) :
    MobilityMatters.Assemble.CollaborativeExploration.depth (ptInst n N par hpar hN hNn) =
      Finset.univ.sup (fun v : Fin N => lvl par v.val) := by
  unfold MobilityMatters.Assemble.CollaborativeExploration.depth
  congr 1
  funext v
  exact ptInst_dist n N par hpar hN hNn v

end MobilityMatters.Survey.CollaborativeExploration.TreeNAgentsParentTree
