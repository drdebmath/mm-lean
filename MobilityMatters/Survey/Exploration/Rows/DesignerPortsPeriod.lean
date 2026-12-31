module

public import MobilityMatters.Survey.Exploration.Models.DesignerPorts
public import MobilityMatters.Formalization.Bound.Exploration.DesignerPorts
public import MobilityMatters.Survey.Exploration.Lemmas.DesignerPortsTree
public import MobilityMatters.Techniques.GraphInstances.PathInstance
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Matching

@[expose] public section

/-!
# Periodic exploration with designer ports: period `≤ 3.5n − 2` with constant memory
([Czyzowicz2012Periodic] Theorem 15; hub task 6381)

Numbering of [Czyzowicz2012Periodic]: Theorem 15 and Lemma 14 are those of the arXiv version
(Theorem 5 in Section 6.2 of the author's version); Sections 3 and 6, Theorem 1 and Lemma 4 are
those of the author's version (Section 2.2, Section 4, Lemmas 1 and 2 of the arXiv version).

Over the generated model `model_designer_ports` (`Assemble/GraphAgents/DesignerPorts.lean`): an
algorithm is a port labelling chosen by the designer and a Mealy automaton, the time is the
**period** (the length of the cycle of the configurations, maximised over the start node), the
memory `⌈log₂ #states⌉` bits.  One algorithm, `dp`, gives the three rows.

**The three-layer partition** ([Czyzowicz2012Periodic] Section 3, Theorem 1 and Lemma 4).  The
paper builds it by a greedy procedure; here `X` is a maximal set with a fixed node `r` whose edges
form a forest and whose closed neighbourhood is connected by its own edges (`Sat`).  Maximality
gives the paper's properties (`Layers`, `exists_layers`): a spanning tree `T` contains all edges at
`X` (the nodes of `X` are saturated); the nodes outside `X` and its neighbours `Y` are leaves of
`T` hung on `Y`, with a second neighbour in `Y`; every node of `Y` has a non-tree neighbour in `Y`.

**The labelling** (Section 6).  Port `0` leads to the parent, the next ports to the children, then
one non-tree edge to `Y`, then the rest (`key`, `cl`).  The children come in the order: ordinary
subtrees, extended leaves (a node of `Y` whose only child is a bottom leaf), leaves, a swapped leaf
(`kind`).  At a swapped leaf (the paper's sham penalty edge) the parent is behind port `1`; a
bottom leaf is swapped when it is the only bottom child of its parent, unless the parent is one of
several extended leaves with the same parent (`Sw`).  The root edge has both ports `0`.

**The automaton** (`pStep`, 14 states).  It walks around the tree; after the last child it probes
the next port (a penalty edge) and comes back.  After a leaf it expects only leaves, after an
extended leaf with a probed leaf only extended leaves or leaves, and probes no more there.  Two
wake-up states lead from any start node to the closed walk (`wake`); the paper has one.

**The count.**  The closed walk has at most `2n − 2 + 2P` moves, `P` the number of probes
(`exc`, `closed_walk`).  `4P ≤ 3n` (`probes_le`) by a discharging argument (`balance`): a probing
node of `Y` without a bottom child is the parent or the grandparent of a node of `X`, so there are
fewer than `2|X|` of them (`card_bond`); a node of `X` pays one probe for its leaf children, and two
for its extended leaves when there are at least two.  Hence the period is at most `⌊35n/10⌋ − 2`,
also for `n = 1` (`1 ≤ 1`) and `n = 2`.  The bound is a counting argument over the run, not a
charge built into the model.

| source | Lean name | status |
|---|---|---|
| [Czyzowicz2012Periodic] Thm 15 (arXiv; Thm 5 of the author's version): period `≤ 3.5n − 2`, constant memory | `obligation_Czyzowicz2012Periodic_designer_ports_2` | PROVED |
| [Gasieniec2008Periodic] Thm 2: period `< 3.75n − 2`, constant memory; the row's bound `⌊375n/100⌋ − 2`, here by the algorithm of [Czyzowicz2012Periodic] | `obligation_Gasieniec2008Periodic_designer_ports_1` | PROVED |
| the survey's memory optimality, upper half: constant memory, period `≤ 3.5n − 2` | `obligation_optimal_memory_designer_ports_upper` | PROVED |
| [Czyzowicz2012Periodic] Thm 1, Lemma 4: the three-layer partition | `Layers`, `exists_layers` | PROVED |
| Section 6: labelling, automaton | `LTree.key`, `pStep`, `dp` | DEFINED |
| Lemma 14 of the arXiv version: every node is visited periodically | `closed_walk`, `wake`, `cycle_bound_explores` | PROVED |
| Section 6, amortisation of the probes | `probes_le` | PROVED |
| non-vacuity: an admitted instance (two-node path) | `path_admitted` | PROVED |

**Declared deviations.**  The rows ask for the bounds of the sources, not for their algorithms: the
algorithm of [Gasieniec2008Periodic] itself and the strict form `< 3.75n − 2` of its Theorem 2 are
not formalised.  The running time of the labelling algorithm (Lemma 3 of the arXiv version,
`O(|E|)`) is not formalised.
-/

noncomputable section

open Classical

namespace MobilityMatters.Survey.Exploration.Rows.DesignerPortsPeriod

open MobilityMatters.Survey.Exploration.DesignerPortsIlcinkas
open MobilityMatters.Formalization
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Assemble.GraphAgents.DesignerPorts
open MobilityMatters.Survey.Exploration.Models

/-! ## The three-layer partition -/

section Layers

variable {V : Type*} (H : SimpleGraph V)

/-- The edges of `H` with an end in `X`. -/
def inc (X : Set V) : SimpleGraph V where
  Adj a b := H.Adj a b ∧ (a ∈ X ∨ b ∈ X)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

/-- The nodes of `X` and their neighbours (the top and the middle layer). -/
def nbh (X : Set V) : Set V := {v | v ∈ X ∨ ∃ x ∈ X, H.Adj x v}

/-- The edges of `H` with both ends in `S`. -/
def ind (S : Set V) : SimpleGraph V where
  Adj a b := H.Adj a b ∧ a ∈ S ∧ b ∈ S
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

/-- A set of nodes that can be saturated together: the edges at `X` form a forest, and the two
upper layers are connected through their own edges. -/
structure Sat (r : V) (X : Set V) : Prop where
  root : r ∈ X
  acyc : (inc H X).IsAcyclic
  conn : ∀ v ∈ nbh H X, (ind H (nbh H X)).Reachable r v

/-- Nodes with at most one neighbour are on no cycle: a graph is acyclic when it is so away from
a set `S` of such nodes. -/
theorem acyclic_of_pendant {G A : SimpleGraph V} (S : Set V) (hA : A.IsAcyclic)
    (h1 : ∀ u v, G.Adj u v → u ∉ S → v ∉ S → A.Adj u v)
    (h2 : ∀ s ∈ S, ∀ u v, G.Adj s u → G.Adj s v → u = v) : G.IsAcyclic := by
  intro a c hc
  have hS : ∀ v ∈ c.support, v ∉ S := by
    intro v hv hvS
    obtain ⟨x, y, hxy, he⟩ := Set.ncard_eq_two.mp (hc.ncard_neighborSet_toSubgraph_eq_two hv)
    have hx : x ∈ c.toSubgraph.neighborSet v := by rw [he]; simp
    have hy : y ∈ c.toSubgraph.neighborSet v := by rw [he]; simp
    exact hxy (h2 v hvS x y (c.toSubgraph.adj_sub hx) (c.toSubgraph.adj_sub hy))
  have hE : ∀ e ∈ c.edges, e ∈ A.edgeSet := by
    intro e he
    induction e with
    | _ u v =>
      exact h1 u v (c.adj_of_mem_edges he) (hS u (c.fst_mem_support_of_mem_edges he))
        (hS v (c.snd_mem_support_of_mem_edges he))
  exact hA _ (hc.transfer hE)

variable {H}

/-- Monotonicity of `nbh`: if `X ⊆ X'`, every node in `X` or adjacent to a node of `X`
belongs to `X'` or is adjacent to a node of `X'`. -/
theorem nbh_mono {X X' : Set V} (h : X ⊆ X') : nbh H X ⊆ nbh H X' := by
  rintro v (hv | ⟨x, hx, hxv⟩)
  · exact Or.inl (h hv)
  · exact Or.inr ⟨x, h hx, hxv⟩

/-- Monotonicity of `ind`: if `S ⊆ S'`, every edge of `ind H S` (an `H`-edge with both
ends in `S`) is also an edge of `ind H S'`. -/
theorem ind_mono {S S' : Set V} (h : S ⊆ S') : ind H S ≤ ind H S' :=
  fun _ _ hab => ⟨hab.1, h hab.2.1, h hab.2.2⟩

/-- One node can be saturated. -/
theorem sat_singleton (r : V) : Sat H r {r} where
  root := rfl
  acyc := by
    refine acyclic_of_pendant (A := ⊥) {v | v ≠ r} SimpleGraph.isAcyclic_bot ?_ ?_
    · intro u v h hu hv
      simp only [Set.mem_ofPred_eq, not_not] at hu hv
      exact absurd (hu.trans hv.symm) h.1.ne
    · intro s hs u v hu hv
      have e : ∀ x, (inc H {r}).Adj s x → x = r := fun x hx => hx.2.resolve_left hs
      rw [e u hu, e v hv]
  conn := by
    have hr : r ∈ nbh H {r} := Or.inl rfl
    intro v hv
    rcases hv with hv | ⟨x, hx, hxv⟩
    · rw [show v = r from hv]
    · have hx : x = r := hx
      subst hx
      exact SimpleGraph.Adj.reachable ⟨hxv, hr, Or.inr ⟨x, rfl, hxv⟩⟩

/-- Saturating one more node `w` that is reached inside the new layers. -/
theorem Sat.add {r : V} {X : Set V} (h : Sat H r X) (w : V)
    (ha : (inc H (insert w X)).IsAcyclic)
    (hw : (ind H (nbh H (insert w X))).Reachable r w) : Sat H r (insert w X) where
  root := Or.inr h.root
  acyc := ha
  conn := by
    have hm : nbh H X ⊆ nbh H (insert w X) := nbh_mono (Set.subset_insert _ _)
    intro v hv
    have hv' := hv
    rcases hv with hv | ⟨x, hx, hxv⟩
    · rcases hv with rfl | hv
      · exact hw
      · exact (h.conn v (Or.inl hv)).mono (ind_mono hm)
    · rcases hx with rfl | hx
      · exact hw.trans (SimpleGraph.Adj.reachable ⟨hxv, Or.inl (Or.inl rfl), hv'⟩)
      · exact (h.conn v (Or.inr ⟨x, hx, hxv⟩)).mono (ind_mono hm)

/-- A node outside the two upper layers with at most one neighbour in them closes no cycle. -/
theorem acyclic_insert_far {r : V} {X : Set V} (h : Sat H r X) (w : V) (hw : w ∉ nbh H X)
    (h1 : ∀ y ∈ nbh H X, ∀ y' ∈ nbh H X, H.Adj w y → H.Adj w y' → y = y') :
    (inc H (insert w X)).IsAcyclic := by
  have hA : (inc H (insert w X) ⊓ ind H (insert w (nbh H X))).IsAcyclic := by
    refine acyclic_of_pendant (A := inc H X) {w} h.acyc ?_ ?_
    · rintro u v ⟨⟨huv, hX⟩, -⟩ hu hv
      refine ⟨huv, ?_⟩
      rcases hX with (hX | hX) | (hX | hX)
      · exact absurd hX hu
      · exact Or.inl hX
      · exact absurd hX hv
      · exact Or.inr hX
    · rintro s rfl u v ⟨-, hu, -, hu'⟩ ⟨-, hv, -, hv'⟩
      exact h1 u (hu'.resolve_left hu.ne') v (hv'.resolve_left hv.ne') hu hv
  refine acyclic_of_pendant (insert w (nbh H X))ᶜ hA ?_ ?_
  · intro u v huv hu hv
    exact ⟨huv, huv.1, not_not.mp hu, not_not.mp hv⟩
  · have key : ∀ s ∈ (insert w (nbh H X))ᶜ, ∀ u, (inc H (insert w X)).Adj s u → u = w := by
      rintro s hs u ⟨hsu, (hX | hX) | (hX | hX)⟩
      · exact absurd (Or.inl hX) hs
      · exact absurd (Or.inr (Or.inl hX)) hs
      · exact hX
      · exact absurd (Or.inr (Or.inr ⟨u, hX, hsu.symm⟩)) hs
    intro s hs u v hu hv
    rw [key s hs u hu, key s hs v hv]

/-- **The three-layer partition** ([Czyzowicz2012Periodic] Theorem 1 and Lemma 4): a set `X` of
saturated nodes and a spanning tree `T` with all edges at `X`; every node outside the two upper
layers is a leaf of `T` hung on the middle layer, with a second neighbour there; every node of the
middle layer has a non-tree neighbour in the middle layer. -/
structure Layers (H : SimpleGraph V) (r : V) (X : Set V) (T : SimpleGraph V) : Prop where
  root : r ∈ X
  le : T ≤ H
  tree : T.IsTree
  sat : ∀ x ∈ X, ∀ u, H.Adj x u → T.Adj x u
  low : ∀ z ∉ nbh H X, ∃ y ∈ nbh H X, ∀ u, T.Adj z u ↔ u = y
  low2 : ∀ z ∉ nbh H X, ∃ y ∈ nbh H X, H.Adj z y ∧ ¬ T.Adj z y
  mid : ∀ y ∈ nbh H X, y ∉ X → ∃ y' ∈ nbh H X, H.Adj y y' ∧ ¬ T.Adj y y'

/-- The three-layer partition exists: for a finite connected graph `H` and a root `r`,
there are a saturated set `X` and a spanning tree `T` satisfying `Layers H r X T` — `T`
contains every edge at `X`, nodes outside `nbh H X` are leaves of `T` hung on the middle
layer with a second neighbour there, and every middle-layer node outside `X` has a
non-tree neighbour in the middle layer. -/
theorem exists_layers [Finite V] (hconn : H.Connected) (r : V) :
    ∃ X T, Layers H r X T := by
  obtain ⟨X, -, hX⟩ := Finite.exists_le_maximal (p := Sat H r) (sat_singleton r)
  have hS := hX.prop
  have hmax : ∀ w ∉ X, ¬ Sat H r (insert w X) := fun w hw h =>
    hw (hX.le_of_ge h (Set.subset_insert _ _) (Set.mem_insert _ _))
  have hNm : ∀ w, nbh H X ⊆ nbh H (insert w X) := fun w => nbh_mono (Set.subset_insert _ _)
  have hXN : X ⊆ nbh H X := fun x hx => Or.inl hx
  -- a node next to the layers has two neighbours in them
  have two : ∀ w ∉ nbh H X, (∃ y ∈ nbh H X, H.Adj w y) →
      ¬ ∀ y ∈ nbh H X, ∀ y' ∈ nbh H X, H.Adj w y → H.Adj w y' → y = y' := by
    rintro w hw ⟨y, hy, hwy⟩ h1
    refine hmax w (fun h => hw (hXN h)) (hS.add w (acyclic_insert_far hS w hw h1) ?_)
    refine ((hS.conn y hy).mono (ind_mono (hNm w))).trans (SimpleGraph.Adj.reachable
      (show (ind H (nbh H (insert w X))).Adj y w from
        ⟨hwy.symm, hNm w hy, Or.inl (Or.inl rfl)⟩))
  -- every node is in the layers or next to them
  have cov : ∀ w ∉ nbh H X, ∃ y ∈ nbh H X, H.Adj w y := by
    intro w hw
    by_contra hno
    obtain ⟨p⟩ := hconn.preconnected r w
    obtain ⟨d, -, hd1, hd2⟩ := p.exists_boundary_dart
      {v | v ∈ nbh H X ∨ ∃ y ∈ nbh H X, H.Adj v y} (Or.inl (hXN hS.root))
      (by rintro (h | h); exacts [hw h, hno h])
    have hb : d.snd ∉ nbh H X := fun h => hd2 (Or.inl h)
    rcases hd1 with ha | ⟨y, hy, hay⟩
    · exact hd2 (Or.inr ⟨d.fst, ha, d.adj.symm⟩)
    · refine hmax d.snd (fun h => hb (hXN h)) (hS.add d.snd (acyclic_insert_far hS _ hb ?_) ?_)
      · intro y1 hy1 _ _ h1
        exact absurd (Or.inr ⟨y1, hy1, h1⟩) hd2
      · have ha' : d.fst ∈ nbh H (insert d.snd X) := Or.inr ⟨d.snd, Or.inl rfl, d.adj.symm⟩
        refine ((hS.conn y hy).mono (ind_mono (hNm _))).trans
          ((SimpleGraph.Adj.reachable
            (show (ind H (nbh H (insert d.snd X))).Adj y d.fst from
              ⟨hay.symm, hNm _ hy, ha'⟩)).trans
            (SimpleGraph.Adj.reachable
              (show (ind H (nbh H (insert d.snd X))).Adj d.fst d.snd from
                ⟨d.adj, ha', Or.inl (Or.inl rfl)⟩)))
  choose! f hf hfa using cov
  let H' : SimpleGraph V :=
    { Adj := fun a b => H.Adj a b ∧ ((a ∈ nbh H X ∧ b ∈ nbh H X) ∨ (a ∉ nbh H X ∧ b = f a) ∨
        (b ∉ nbh H X ∧ a = f b))
      symm := ⟨fun a b h => ⟨h.1.symm, by
        rcases h.2 with h | h | h
        · exact Or.inl h.symm
        · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inl h)⟩⟩
      loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  have hN' : ∀ v ∈ nbh H X, H'.Reachable r v := fun v hv =>
    (hS.conn v hv).mono (show ind H (nbh H X) ≤ H' from fun a b h => ⟨h.1, Or.inl h.2⟩)
  have hR : ∀ v, H'.Reachable r v := by
    intro v
    by_cases hv : v ∈ nbh H X
    · exact hN' v hv
    · exact (hN' _ (hf v hv)).trans
        (SimpleGraph.Adj.reachable
          (show H'.Adj (f v) v from ⟨(hfa v hv).symm, Or.inr (Or.inr ⟨hv, rfl⟩)⟩))
  have hc' : H'.Connected := by
    have : Nonempty V := ⟨r⟩
    exact ⟨fun a b => (hR a).symm.trans (hR b)⟩
  have hle : inc H X ≤ H' := by
    rintro a b ⟨hab, h | h⟩
    · exact ⟨hab, Or.inl ⟨hXN h, Or.inr ⟨a, h, hab⟩⟩⟩
    · exact ⟨hab, Or.inl ⟨Or.inr ⟨b, h, hab.symm⟩, hXN h⟩⟩
  obtain ⟨T, hT1, hT2, hT⟩ := hc'.exists_isTree_le_of_le_of_isAcyclic hle hS.acyc
  have hlow : ∀ z ∉ nbh H X, ∀ u, T.Adj z u ↔ u = f z := by
    intro z hz
    have hto : ∀ u, T.Adj z u → u = f z := by
      intro u hu
      rcases (hT2 hu).2 with h | h | h
      · exact absurd h.1 hz
      · exact h.2
      · exact absurd (h.2 ▸ hf u h.1) hz
    intro u
    refine ⟨hto u, ?_⟩
    rintro rfl
    obtain ⟨p⟩ := hT.connected.preconnected z r
    cases p with
    | nil => exact absurd (hXN hS.root) hz
    | cons h q => exact hto _ h ▸ h
  refine ⟨X, T, hS.root, fun a b h => (hT2 h).1, hT, fun x hx u hu => hT1 ⟨hu, Or.inl hx⟩,
    fun z hz => ⟨f z, hf z hz, hlow z hz⟩, ?_, ?_⟩
  · intro z hz
    by_contra hno
    push Not at hno
    refine two z hz ⟨f z, hf z hz, hfa z hz⟩ ?_
    intro y hy y' hy' h h'
    rw [(hlow z hz y).mp (hno y hy h), (hlow z hz y').mp (hno y' hy' h')]
  · intro y hy hyX
    by_contra hno
    push Not at hno
    refine hmax y hyX (hS.add y ?_ ((hS.conn y hy).mono (ind_mono (hNm y))))
    refine acyclic_of_pendant (nbh H X)ᶜ hT.isAcyclic ?_ ?_
    · rintro u v ⟨huv, (h | h) | (h | h)⟩ hu hv
      · exact h ▸ hno v (not_not.mp hv) (h ▸ huv)
      · exact hT1 ⟨huv, Or.inl h⟩
      · exact h ▸ (hno u (not_not.mp hu) (h ▸ huv.symm)).symm
      · exact hT1 ⟨huv, Or.inr h⟩
    · have key : ∀ s ∈ (nbh H X)ᶜ, ∀ u, (inc H (insert y X)).Adj s u → u = y := by
        rintro s hs u ⟨hsu, (h | h) | (h | h)⟩
        · exact absurd (h ▸ hy) hs
        · exact absurd (hXN h) hs
        · exact h
        · exact absurd (Or.inr ⟨u, h, hsu.symm⟩) hs
      intro s hs u v hu hv
      rw [key s hs u hu, key s hs v hv]

/-- The parent map of the breadth-first tree of a tree `T` gives back all edges of `T`. -/
theorem tree_adj_iff [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) (r r₁ : V)
    (hr : T.Adj r r₁) (u v : V) : T.Adj u v ↔
      (tpar hT.connected r r₁ u = v ∨ tpar hT.connected r r₁ v = u) := by
  set par := tpar hT.connected r r₁ with hpar
  have hadj : ∀ v, T.Adj v (par v) := (bfsCert hT.connected r r₁ hr).adj
  constructor
  swap
  · rintro (h | h)
    · exact h ▸ hadj u
    · exact h ▸ (hadj v).symm
  let P : SimpleGraph V :=
    { Adj := fun a b => T.Adj a b ∧ (par a = b ∨ par b = a)
      symm := ⟨fun a b h => ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  have hreach : ∀ k v, T.dist r v ≤ k → P.Reachable v r := by
    intro k
    induction k with
    | zero =>
      intro v hv
      rw [eq_of_dist_zero hT.connected r v (by omega)]
    | succ k ih =>
      intro v hv
      by_cases hvr : v = r
      · rw [hvr]
      · have h1 : par v = bpar hT.connected r v := by rw [hpar]; unfold tpar; rw [ite_eq_right hvr]
        have h2 := bpar_dist hT.connected r v
        exact (SimpleGraph.Adj.reachable (show P.Adj v (par v) from ⟨hadj v, Or.inl rfl⟩)).trans
          (ih _ (by rw [h1, h2]; omega))
  have hP : P.Connected := by
    have : Nonempty V := ⟨r⟩
    exact ⟨fun a b => (hreach _ a le_rfl).trans (hreach _ b le_rfl).symm⟩
  intro h
  exact ((SimpleGraph.isTree_iff_minimal_connected.mp hT).le_of_le hP (fun a b h => h.1) h).2

end Layers

/-! ## The labelling -/

section Labelling

variable {V : Type*} [Fintype V]

/-- **The layered spanning tree**, read through its parent map: the facts of the three-layer
partition that the labelling uses. -/
structure LTree (H : SimpleGraph V) (par : V → V) where
  /-- the tree certificate -/
  cert : TreeCert H par
  /-- the saturated nodes -/
  X : Set V
  root : cert.r ∈ X
  ends : ∀ v, par (par v) = v → v = cert.r ∨ v = par cert.r
  sat : ∀ x ∈ X, ∀ u, H.Adj x u → u = par x ∨ par u = x
  low : ∀ z ∉ nbh H X, children par z = ∅
  low2 : ∀ z ∉ nbh H X, ∃ y ∈ nbh H X, H.Adj z y ∧ y ≠ par z ∧ par y ≠ z
  mid : ∀ y ∈ nbh H X, y ∉ X → ∃ y' ∈ nbh H X, H.Adj y y' ∧ y' ≠ par y ∧ par y' ≠ y

/-- Every connected graph with an edge has a layered spanning tree. -/
theorem exists_ltree {H : SimpleGraph V} (hconn : H.Connected) (r r₁ : V) (h : H.Adj r r₁) :
    ∃ par : V → V, Nonempty (LTree H par) := by
  obtain ⟨X, T, hL⟩ := exists_layers hconn r
  have hr : T.Adj r r₁ := hL.sat r hL.root r₁ h
  let C := bfsCert hL.tree.connected r r₁ hr
  have hiff := tree_adj_iff hL.tree r r₁ hr
  refine ⟨tpar hL.tree.connected r r₁, ⟨⟨⟨fun v => hL.le (C.adj v), C.r, C.root, C.S, C.self_mem,
    C.cover, C.card_le, C.root_cover, C.root_card⟩, X, hL.root, ?_, ?_, ?_, ?_, ?_⟩⟩⟩
  · intro v hv
    change v = r ∨ v = tpar hL.tree.connected r r₁ r
    have e1 : ∀ x, x ≠ r → tpar hL.tree.connected r r₁ x = bpar hL.tree.connected r x :=
      fun x hx => by unfold tpar; rw [ite_eq_right hx]
    by_contra hno
    push Not at hno
    have h2 : tpar hL.tree.connected r r₁ v ≠ r := fun h' =>
      hno.2 (hv.symm.trans (congrArg (tpar hL.tree.connected r r₁) h'))
    have h3 := bpar_dist hL.tree.connected r v
    have h4 := bpar_dist hL.tree.connected r (tpar hL.tree.connected r r₁ v)
    rw [← e1 _ h2, hv] at h4
    rw [← e1 _ hno.1] at h3
    have := dist_pos hL.tree.connected r v hno.1
    omega
  · intro x hx u hu
    rcases (hiff x u).mp (hL.sat x hx u hu) with h | h
    · exact Or.inl h.symm
    · exact Or.inr h
  · intro z hz
    obtain ⟨y, -, hy⟩ := hL.low z hz
    rw [Finset.eq_empty_iff_forall_notMem]
    intro u hu
    obtain ⟨h1, h2⟩ := mem_children.mp hu
    exact h2 (((hy u).mp ((hiff z u).mpr (Or.inr h1))).trans
      ((hy _).mp ((hiff z _).mpr (Or.inl rfl))).symm)
  · intro z hz
    obtain ⟨y, hy, h1, h2⟩ := hL.low2 z hz
    exact ⟨y, hy, h1, fun h => h2 ((hiff z y).mpr (Or.inl h.symm)),
      fun h => h2 ((hiff z y).mpr (Or.inr h))⟩
  · intro z hz hzX
    obtain ⟨y, hy, h1, h2⟩ := hL.mid z hz hzX
    exact ⟨y, hy, h1, fun h => h2 ((hiff z y).mpr (Or.inl h.symm)),
      fun h => h2 ((hiff z y).mpr (Or.inr h))⟩

variable {H : SimpleGraph V} {par : V → V} (L : LTree H par)

namespace LTree

/-- The bottom-layer children of `v`. -/
def zk (v : V) : Finset V := (children par v).filter (· ∉ nbh H L.X)

/-- An **extended leaf**: a middle-layer node whose only child is in the bottom layer. -/
def Ext (v : V) : Prop := v ∈ nbh H L.X ∧ v ∉ L.X ∧ ∃ z ∉ nbh H L.X, children par v = {z}

/-- The extended leaf `v` has a sibling that is an extended leaf. -/
def Multi (v : V) : Prop :=
  IsChild par (par v) v ∧ 2 ≤ ((children par (par v)).filter L.Ext).card

/-- The bottom-layer nodes at which the ports are **swapped** (the sham penalty edge of
[Czyzowicz2012Periodic] Section 6). -/
def Sw (z : V) : Prop :=
  z ∉ nbh H L.X ∧ (L.zk (par z)).card = 1 ∧ ¬ (L.Ext (par z) ∧ L.Multi (par z))

/-- The **kind** of a node: `5` a swapped leaf, `2` an extended leaf without and `3` with such a
sibling, `4` another unsaturated leaf, `1` any other node. -/
def kind (v : V) : ℕ :=
  if L.Sw v then 5 else if L.Ext v then (if L.Multi v then 3 else 2)
  else if v ∉ L.X ∧ children par v = ∅ then 4 else 1

/-- Kind `5` is exactly the swapped leaves: `L.kind v = 5` iff `L.Sw v`, i.e. `v` lies
outside `nbh H L.X`, has exactly one bottom-layer child of its parent, and its parent is
not an extended leaf with a multi sibling. -/
theorem kind_eq5 {v : V} : L.kind v = 5 ↔ L.Sw v := by
  unfold kind; split_ifs <;> simp_all
/-- Kind `3` is exactly the extended leaves with an extended-leaf sibling: `L.kind v = 3`
iff `L.Ext v` and `L.Multi v` (at least two children of `par v` are extended leaves). -/
theorem kind_eq3 {v : V} : L.kind v = 3 ↔ L.Ext v ∧ L.Multi v := by
  unfold kind
  split_ifs with h1 h2 h3 h4 <;> simp_all
  exact fun h => absurd h.1 h1.1
/-- Kind `2` is exactly the extended leaves without an extended-leaf sibling: `L.kind v = 2`
iff `L.Ext v` and `¬ L.Multi v`. -/
theorem kind_eq2 {v : V} : L.kind v = 2 ↔ L.Ext v ∧ ¬ L.Multi v := by
  unfold kind
  split_ifs with h1 h2 h3 h4 <;> simp_all
  exact fun h => absurd h.1 h1.1
/-- The kind of any node `v` lies in `1, …, 5`: the cases of `kind` are `5` (swapped),
`3` or `2` (extended), `4` (other unsaturated leaf), and `1` (everything else). -/
theorem kind_mem (v : V) : 1 ≤ L.kind v ∧ L.kind v ≤ 5 := by
  unfold kind; split_ifs <;> omega

/-- A bottom-layer node is not saturated: if `z ∉ nbh H L.X`, then `z ∉ L.X`, since
`L.X ⊆ nbh H L.X`. -/
theorem low_notX {z : V} (hz : z ∉ nbh H L.X) : z ∉ L.X := fun h => hz (Or.inl h)

/-- A bottom-layer node has kind `4` or `5`: if `z ∉ nbh H L.X`, it is not an extended
leaf, so `L.kind z` is `5` when `z` is swapped and `4` otherwise (it is outside `L.X`
and, by `L.low`, has no children). -/
theorem kind_low {z : V} (hz : z ∉ nbh H L.X) : L.kind z = 4 ∨ L.kind z = 5 := by
  unfold kind
  have h1 : ¬ L.Ext z := fun h => hz h.1
  have h2 := L.low_notX hz
  have h3 := L.low z hz
  split_ifs with h4 <;> simp_all

/-- Kind `4` records an unsaturated childless node: if `L.kind v = 4`, then
`v ∉ L.X` and `children par v = ∅`. -/
theorem kind4 {v : V} (h : L.kind v = 4) : v ∉ L.X ∧ children par v = ∅ := by
  unfold kind at h
  split_ifs at h <;> first | (exfalso; omega) | assumption

/-- Saturated nodes have kind `1`: if `v ∈ L.X`, then `L.kind v = 1`, since `v` is
neither swapped nor an extended leaf nor an unsaturated leaf. -/
theorem kind_X {v : V} (h : v ∈ L.X) : L.kind v = 1 := by
  unfold kind
  split_ifs with h1 h2 h3 h4
  · exact absurd (Or.inl h) h1.1
  · exact absurd h h2.2.1
  · exact absurd h h2.2.1
  · exact absurd h h4.1
  · rfl

/-- A node of kind `1` that is not saturated has a child, and is not an extended leaf. -/
theorem kind1 {v : V} (h : L.kind v = 1) (hX : v ∉ L.X) :
    (children par v).Nonempty ∧ ¬ L.Ext v := by
  unfold kind at h
  split_ifs at h <;> first
    | (exfalso; omega)
    | exact ⟨Finset.nonempty_iff_ne_empty.mpr
        (fun h' => ‹¬ (v ∉ L.X ∧ children par v = ∅)› ⟨hX, h'⟩), ‹¬ L.Ext v›⟩

/-- The parent of a middle-layer child of kind other than `1` is saturated. -/
theorem par_X {v u : V} (hu : IsChild par v u) (hN : u ∈ nbh H L.X) (hk : L.kind u ≠ 1) :
    v ∈ L.X := by
  have huX : u ∉ L.X := fun h => hk (L.kind_X h)
  rcases hN with h | ⟨x, hx, hxu⟩
  · exact absurd h huX
  rcases L.sat x hx u hxu with h | h
  · -- `x` is a child of `u` or its parent
    by_cases hxv : x = v
    · exact hxv ▸ hx
    · have hch : x ∈ children par u := mem_children.mpr ⟨h.symm, fun h' => hxv (h'.trans hu.1)⟩
      exfalso
      apply hk
      have h1 : ¬ L.Sw u := fun h => h.1 (Or.inr ⟨x, hx, hxu⟩)
      have h2 : ¬ L.Ext u := by
        rintro ⟨-, -, z, hz, hzc⟩
        rw [hzc, Finset.mem_singleton] at hch
        exact hz (Or.inl (hch ▸ hx))
      have h3 : ¬ (u ∉ L.X ∧ children par u = ∅) := fun h => by
        rw [h.2] at hch; exact absurd hch (Finset.notMem_empty _)
      unfold kind
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
  · exact (h.symm.trans hu.1) ▸ hx

/-- Children of a saturated node are in the upper layers. -/
theorem child_nbh {v u : V} (hv : v ∈ L.X) (hu : IsChild par v u) : u ∈ nbh H L.X :=
  Or.inr ⟨v, hv, by have := L.cert.adj u; rw [hu.1] at this; exact this.symm⟩

/-- Below an unsaturated node, the children are of kind `1`, or in the bottom layer. -/
theorem child_unsat {v u : V} (hv : v ∉ L.X) (hu : IsChild par v u) (hk : L.kind u ≠ 1) :
    u ∉ nbh H L.X := fun h => hv (L.par_X hu h hk)

/-- Extended leaves with the same parent: a node of kind `2` is alone, a node of kind `3` is not. -/
theorem ext_sib {v u u' : V} (hu : IsChild par v u) (hu' : IsChild par v u')
    (h : L.kind u = 2) (h' : L.kind u' = 2 ∨ L.kind u' = 3) : u = u' := by
  obtain ⟨h1, h2⟩ := L.kind_eq2.mp h
  have h1' : L.Ext u' := by
    rcases h' with h' | h'
    · exact (L.kind_eq2.mp h').1
    · exact (L.kind_eq3.mp h').1
  by_contra hne
  apply h2
  have hp : par u = v := hu.1
  refine ⟨hp.symm ▸ hu, ?_⟩
  rw [hp, ← Finset.card_pair hne]
  apply Finset.card_le_card
  intro x hx
  rw [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact Finset.mem_filter.mpr ⟨mem_children.mpr hu, h1⟩
  · exact Finset.mem_filter.mpr ⟨mem_children.mpr hu', h1'⟩

/-- The children of kind `3` are at least two. -/
theorem kind3_two {v u : V} (hu : IsChild par v u) (h : L.kind u = 3) :
    2 ≤ ((children par v).filter (fun u' => L.kind u' = 3)).card := by
  obtain ⟨h1, h2, h3⟩ := L.kind_eq3.mp h
  rw [hu.1] at h3
  refine h3.trans (Finset.card_le_card ?_)
  intro x hx
  obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
  have hx1' := mem_children.mp hx1
  refine Finset.mem_filter.mpr ⟨hx1, L.kind_eq3.mpr ⟨hx2, ?_⟩⟩
  have hp : par x = v := hx1'.1
  exact ⟨hp.symm ▸ hx1', by rw [hp]; exact h3⟩

/-- The kind of the child of an extended leaf. -/
theorem ext_child {v z : V} (h : L.Ext v) (hz : z ∈ children par v) :
    z ∉ nbh H L.X ∧ children par v = {z} ∧ (L.kind z = 4 ↔ L.kind v = 3) ∧
      (L.kind z = 5 ↔ L.kind v = 2) := by
  obtain ⟨h1, h2, z', hz', hc⟩ := h
  have : z = z' := by rw [hc, Finset.mem_singleton] at hz; exact hz
  subst this
  have hp : par z = v := (mem_children.mp hz).1
  have hE : L.Ext v := ⟨h1, h2, z, hz', hc⟩
  have hzk : (L.zk v).card = 1 := by
    unfold zk
    rw [hc, Finset.filter_singleton, ite_eq_left hz', Finset.card_singleton]
  have h5 : L.kind z = 5 ↔ L.kind v = 2 := by
    rw [L.kind_eq5, L.kind_eq2]
    unfold Sw
    rw [hp]
    constructor
    · rintro ⟨-, -, h⟩; exact ⟨hE, fun h' => h ⟨hE, h'⟩⟩
    · rintro ⟨-, h⟩; exact ⟨hz', hzk, fun h' => h h'.2⟩
  refine ⟨hz', hc, ?_, h5⟩
  have a := L.kind_low hz'
  have b : L.kind v = 2 ∨ L.kind v = 3 := by
    rw [L.kind_eq2, L.kind_eq3]
    by_cases h : L.Multi v
    · exact Or.inr ⟨hE, h⟩
    · exact Or.inl ⟨hE, h⟩
  omega

/-- A swapped child is the only child of kind other than `1`. -/
theorem sw_alone {v u u' : V} (hu : IsChild par v u) (hu' : IsChild par v u')
    (h : L.kind u = 5) (hne : u' ≠ u) : L.kind u' = 1 := by
  obtain ⟨h1, h2, -⟩ := L.kind_eq5.mp h
  by_contra hk
  have hvX : v ∉ L.X := fun hv => h1 (L.child_nbh hv hu)
  have h3 := L.child_unsat hvX hu' hk
  rw [hu.1] at h2
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h2
  have e : ∀ x, IsChild par v x → x ∉ nbh H L.X → x = a := fun x hx hx' => by
    have : x ∈ L.zk v := Finset.mem_filter.mpr ⟨mem_children.mpr hx, hx'⟩
    rwa [ha, Finset.mem_singleton] at this
  exact hne ((e u' hu' h3).trans (e u hu h1).symm)

/-- Below an unsaturated node of kind `1`, a leaf child has a sibling; two leaf children when it is
not swapped. -/
theorem leaf_sib {v u : V} (hv : v ∉ L.X) (hk : L.kind v = 1) (hu : IsChild par v u)
    (h : L.kind u = 4) : 2 ≤ ((children par v).filter (fun u' => L.kind u' = 4)).card := by
  have h1 := L.child_unsat hv hu (by omega)
  have hE := (L.kind1 hk hv).2
  have hmem : u ∈ L.zk v := Finset.mem_filter.mpr ⟨mem_children.mpr hu, h1⟩
  have hns : ¬ L.Sw u := fun h' => by have := L.kind_eq5.mpr h'; omega
  have hz : (L.zk v).card ≠ 1 := by
    intro hc
    apply hns
    refine ⟨h1, ?_, ?_⟩
    · rw [hu.1]; exact hc
    · rw [hu.1]; exact fun h' => hE h'.1
  have hpos : 0 < (L.zk v).card := Finset.card_pos.mpr ⟨u, hmem⟩
  refine (show 2 ≤ (L.zk v).card by omega).trans (Finset.card_le_card ?_)
  intro x hx
  obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
  refine Finset.mem_filter.mpr ⟨hx1, ?_⟩
  rcases L.kind_low hx2 with h' | h'
  · exact h'
  · exfalso
    by_cases hxu : u = x
    · subst hxu; omega
    · have := L.sw_alone (mem_children.mp hx1) hu h' hxu
      omega

/-- A kind-`1` parent of a swapped leaf is unsaturated with at least two children:
if `L.kind v = 1`, `IsChild par v u` (so `par u = v`) and `L.kind u = 5`, then
`v ∉ L.X` and `2 ≤ (children par v).card` — a single child `u` would make `v` an
extended leaf. -/
theorem sw_sib {v u : V} (hk : L.kind v = 1) (hu : IsChild par v u)
    (h : L.kind u = 5) : v ∉ L.X ∧ 2 ≤ (children par v).card := by
  have h1 := (L.kind_eq5.mp h).1
  have hv : v ∉ L.X := fun hv => h1 (L.child_nbh hv hu)
  refine ⟨hv, ?_⟩
  by_contra hc
  have hpos : 0 < (children par v).card := Finset.card_pos.mpr ⟨u, mem_children.mpr hu⟩
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (show (children par v).card = 1 by omega)
  have hua : u = a := by have := mem_children.mpr hu; rwa [ha, Finset.mem_singleton] at this
  subst hua
  apply (L.kind1 hk hv).2
  refine ⟨?_, hv, u, h1, ha⟩
  by_contra hN
  have := L.low v hN
  rw [this] at ha
  exact absurd ha.symm (Finset.singleton_ne_empty _)

/-! ### The key and the ports -/

/-- The second middle-layer neighbour of a bottom-layer node. -/
def alt (z : V) : V := if h : z ∉ nbh H L.X then Classical.choose (L.low2 z h) else z

theorem alt_spec {z : V} (h : z ∉ nbh H L.X) :
    L.alt z ∈ nbh H L.X ∧ H.Adj z (L.alt z) ∧ L.alt z ≠ par z ∧ par (L.alt z) ≠ z := by
  unfold alt
  rw [dite_eq_left h]
  exact Classical.choose_spec (L.low2 z h)

/-- The class of the neighbour `u` of `v`: the parent, the children by kind, the other
middle-layer neighbours, the rest; at a swapped leaf a non-tree neighbour before the parent. -/
def cl (v u : V) : ℕ :=
  if L.Sw v then (if u = L.alt v then 0 else if u = par v then 1 else 2)
  else if u = par v then 0 else if par u = v then L.kind u
  else if u ∈ nbh H L.X then 6 else 7

/-- **The key of the labelling**: the class, then an enumeration of the nodes. -/
def key (v u : V) : ℕ := (Fintype.equivFin V u).val + L.cl v u * Fintype.card V

theorem key_lt {v u u' : V} (h : L.cl v u < L.cl v u') : L.key v u < L.key v u' := by
  unfold key
  have h1 := (Fintype.equivFin V u).isLt
  have h2 : (L.cl v u + 1) * Fintype.card V ≤ L.cl v u' * Fintype.card V :=
    Nat.mul_le_mul_right _ h
  rw [Nat.add_mul, one_mul] at h2
  omega

theorem cl_le {v u u' : V} (h : L.key v u < L.key v u') : L.cl v u ≤ L.cl v u' := by
  by_contra hc
  have := L.key_lt (show L.cl v u' < L.cl v u by omega)
  omega

theorem key_inj (v : V) : Function.Injective (L.key v) := by
  intro u u' h
  have e : ∀ x, L.key v x % Fintype.card V = (Fintype.equivFin V x).val := fun x => by
    unfold key; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (Fin.isLt _)]
  have h1 := e u
  rw [h, e u'] at h1
  exact (Fintype.equivFin V).injective (Fin.ext h1.symm)

/-- The degree of `v`. -/
abbrev dg (_ : LTree H par) (v : V) : ℕ := (nbrs H v).card
/-- The neighbour of `v` behind the port `p`. -/
abbrev nb (v : V) (p : ℕ) : V := nbrAt H L.key L.key_inj v p
/-- The port of `v` that leads to `u`. -/
abbrev pt (v u : V) : ℕ := rk H L.key v u
/-- The number of children of `v`. -/
abbrev nc (_ : LTree H par) (v : V) : ℕ := (children par v).card

include L in
theorem par_nbr (v : V) : par v ∈ nbrs H v := (mem_nbrs H).mpr (L.cert.adj v)
include L in
theorem child_nbr {v u : V} (h : IsChild par v u) : u ∈ nbrs H v := by
  rw [mem_nbrs]; have := L.cert.adj u; rw [h.1] at this; exact this.symm
theorem dg_pos (v : V) : 0 < L.dg v := Finset.card_pos.mpr ⟨_, L.par_nbr v⟩

theorem cl_par {v : V} (h : ¬ L.Sw v) : L.cl v (par v) = 0 := by
  unfold cl; rw [ite_eq_right h, ite_eq_left rfl]
theorem cl_child {v u : V} (h : ¬ L.Sw v) (hu : IsChild par v u) : L.cl v u = L.kind u := by
  unfold cl; rw [ite_eq_right h, ite_eq_right hu.2, ite_eq_left hu.1]
theorem cl_mid {v u : V} (h : ¬ L.Sw v) (h1 : u ≠ par v) (h2 : par u ≠ v) (h3 : u ∈ nbh H L.X) :
    L.cl v u = 6 := by
  unfold cl; rw [ite_eq_right h, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
theorem cl_rest {v u : V} (h : ¬ L.Sw v) (h1 : u ≠ par v) (h2 : par u ≠ v) (h3 : u ∉ nbh H L.X) :
    L.cl v u = 7 := by
  unfold cl; rw [ite_eq_right h, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]

/-- A set of neighbours with smaller keys bounds the port from below. -/
theorem card_le_pt {v u : V} (s : Finset V) (h : ∀ x ∈ s, x ∈ nbrs H v ∧ L.cl v x < L.cl v u) :
    s.card ≤ L.pt v u := by
  apply Finset.card_le_card
  intro x hx
  exact Finset.mem_filter.mpr ⟨(h x hx).1, L.key_lt (h x hx).2⟩

theorem pt_par {v : V} (h : ¬ L.Sw v) : L.pt v (par v) = 0 := by
  refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr ?_)
  intro x hx hlt
  have h1 := L.cl_le hlt
  rw [L.cl_par h] at h1
  have hxp : x ≠ par v := fun h' => by rw [h'] at hlt; exact lt_irrefl _ hlt
  have h2 := (L.kind_mem x).1
  unfold cl at h1
  rw [ite_eq_right h, ite_eq_right hxp] at h1
  split_ifs at h1 <;> omega

theorem nb_zero {v : V} (h : ¬ L.Sw v) : L.nb v 0 = par v := by
  rw [← L.pt_par h]; exact nbrAt_rk H L.key L.key_inj (L.par_nbr v)

theorem par_not_child (v : V) : par v ∉ children par v := fun h => (mem_children.mp h).2 rfl

theorem pt_child {v u : V} (h : ¬ L.Sw v) (hu : IsChild par v u) :
    1 ≤ L.pt v u ∧ L.pt v u ≤ L.nc v := by
  have hk := L.kind_mem u
  constructor
  · refine le_trans (by simp) (L.card_le_pt (v := v) (u := u) {par v} ?_)
    intro x hx
    rw [Finset.mem_singleton] at hx
    subst hx
    exact ⟨L.par_nbr v, by rw [L.cl_par h, L.cl_child h hu]; omega⟩
  · have hsub : (nbrs H v).filter (fun u' => L.key v u' < L.key v u) ⊆
        insert (par v) ((children par v).erase u) := by
      intro x hx
      obtain ⟨-, hlt⟩ := Finset.mem_filter.mp hx
      have h1 := L.cl_le hlt
      rw [L.cl_child h hu] at h1
      by_cases hxp : x = par v
      · exact Finset.mem_insert.mpr (Or.inl hxp)
      · refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨?_, ?_⟩)
        · rintro rfl; exact lt_irrefl _ hlt
        · refine mem_children.mpr ⟨?_, hxp⟩
          by_contra hpx
          unfold cl at h1
          rw [ite_eq_right h, ite_eq_right hxp, ite_eq_right hpx] at h1
          split_ifs at h1 <;> omega
    refine (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans ?_)
    rw [Finset.card_erase_of_mem (mem_children.mpr hu)]
    have : 0 < (children par v).card := Finset.card_pos.mpr ⟨u, mem_children.mpr hu⟩
    change _ ≤ (children par v).card
    omega

include L in
theorem tree_sub (v : V) : insert (par v) (children par v) ⊆ nbrs H v := by
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact L.par_nbr v
  · exact L.child_nbr (mem_children.mp hx)

theorem tree_card (v : V) : (insert (par v) (children par v)).card = L.nc v + 1 :=
  Finset.card_insert_of_notMem (par_not_child v)

theorem nc_lt (v : V) : L.nc v < L.dg v := by
  have := Finset.card_le_card (L.tree_sub v)
  rw [L.tree_card] at this
  exact this

theorem pt_other {v u : V} (h : ¬ L.Sw v) (h1 : u ≠ par v) (h2 : par u ≠ v) :
    L.nc v + 1 ≤ L.pt v u := by
  rw [← L.tree_card]
  apply L.card_le_pt
  intro x hx
  refine ⟨L.tree_sub v hx, ?_⟩
  have h6 : 6 ≤ L.cl v u := by
    by_cases h3 : u ∈ nbh H L.X
    · rw [L.cl_mid h h1 h2 h3]
    · rw [L.cl_rest h h1 h2 h3]; omega
  rcases Finset.mem_insert.mp hx with rfl | hx
  · rw [L.cl_par h]; omega
  · rw [L.cl_child h (mem_children.mp hx)]
    have := (L.kind_mem x).2
    omega

theorem nb_spec {v : V} {p : ℕ} (hp : p < L.dg v) : L.nb v p ∈ nbrs H v ∧ L.pt v (L.nb v p) = p :=
  nbrAt_spec H L.key L.key_inj hp

theorem nb_pt {v u : V} (hu : u ∈ nbrs H v) : L.nb v (L.pt v u) = u :=
  nbrAt_rk H L.key L.key_inj hu

/-- The ports `1, …, nc v` lead to the children. -/
theorem nb_child {v : V} (h : ¬ L.Sw v) {p : ℕ} (h1 : 1 ≤ p) (h2 : p ≤ L.nc v) :
    IsChild par v (L.nb v p) := by
  have hlt := L.nc_lt v
  obtain ⟨hn, hr⟩ := L.nb_spec (v := v) (p := p) (by omega)
  have hne : L.nb v p ≠ par v := fun h' => by rw [h', L.pt_par h] at hr; omega
  refine ⟨?_, hne⟩
  by_contra hp
  have := L.pt_other h hne hp
  omega

/-- The kinds of the children do not decrease along the ports. -/
theorem kind_mono {v : V} (h : ¬ L.Sw v) {p q : ℕ} (h1 : 1 ≤ p) (hpq : p ≤ q) (h2 : q ≤ L.nc v) :
    L.kind (L.nb v p) ≤ L.kind (L.nb v q) := by
  have hc := L.nb_child h h1 (hpq.trans h2)
  have hc' := L.nb_child h (h1.trans hpq) h2
  rcases Nat.eq_or_lt_of_le hpq with rfl | hlt
  · exact le_rfl
  have hd := L.nc_lt v
  have e1 := (L.nb_spec (v := v) (p := p) (by omega)).2
  have e2 := (L.nb_spec (v := v) (p := q) (by omega)).2
  rw [← L.cl_child h hc, ← L.cl_child h hc']
  by_contra hcon
  have := rk_lt_rk H L.key (v := v) (L.child_nbr hc') (L.key_lt (not_le.mp hcon))
  change L.pt v _ < L.pt v _ at this
  omega

theorem dg_X {v : V} (h : v ∈ L.X) : L.dg v = L.nc v + 1 := by
  rw [← L.tree_card]
  refine congrArg Finset.card (Finset.Subset.antisymm ?_ (L.tree_sub v))
  intro u hu
  by_cases hp : u = par v
  · exact Finset.mem_insert.mpr (Or.inl hp)
  · exact Finset.mem_insert_of_mem (mem_children.mpr
      ⟨(L.sat v h u ((mem_nbrs H).mp hu)).resolve_left hp, hp⟩)

/-- **The probe**: at an unsaturated node, the first port after the children leads to a
middle-layer node, which is entered through a port other than `0`. -/
theorem probe {v : V} (h : ¬ L.Sw v) (hX : v ∉ L.X) :
    L.nc v + 1 < L.dg v ∧ 1 ≤ L.pt (L.nb v (L.nc v + 1)) v := by
  have hy : ∃ y ∈ nbh H L.X, H.Adj v y ∧ y ≠ par v ∧ par y ≠ v := by
    by_cases hN : v ∈ nbh H L.X
    · exact L.mid v hN hX
    · exact L.low2 v hN
  obtain ⟨y, hyN, hvy, hy1, hy2⟩ := hy
  have hyn : y ∈ nbrs H v := (mem_nbrs H).mpr hvy
  have hd : L.nc v + 1 < L.dg v := lt_of_le_of_lt (L.pt_other h hy1 hy2) (rk_lt H L.key hyn)
  refine ⟨hd, ?_⟩
  obtain ⟨hn, hr⟩ := L.nb_spec hd
  set u := L.nb v (L.nc v + 1)
  have hu1 : u ≠ par v := fun h' => by rw [h', L.pt_par h] at hr; omega
  have hu2 : par u ≠ v := fun h' => by have := (L.pt_child h ⟨h', hu1⟩).2; omega
  have huN : u ∈ nbh H L.X := by
    by_contra huN
    have := L.card_le_pt (v := v) (u := u) (insert y (insert (par v) (children par v))) (by
      intro x hx
      rw [L.cl_rest h hu1 hu2 huN]
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ⟨hyn, by rw [L.cl_mid h hy1 hy2 hyN]; omega⟩
      · refine ⟨L.tree_sub v hx, ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hx
        · rw [L.cl_par h]; omega
        · rw [L.cl_child h (mem_children.mp hx)]
          have := (L.kind_mem x).2
          omega)
    rw [Finset.card_insert_of_notMem, L.tree_card] at this
    · omega
    · intro hx
      rcases Finset.mem_insert.mp hx with hx | hx
      · exact hy1 hx
      · exact hy2 (mem_children.mp hx).1
  have hus : ¬ L.Sw u := fun h' => h'.1 huN
  by_contra h0
  have h0 : L.pt u v = 0 := by omega
  have hvu : v ∈ nbrs H u := (mem_nbrs H).mpr ((mem_nbrs H).mp hn).symm
  have := L.nb_pt hvu
  rw [h0, L.nb_zero hus] at this
  exact hu2 this

/-- A swapped leaf has its parent at port `1`. -/
theorem sw_ports {z : V} (h : L.Sw z) : L.pt z (par z) = 1 ∧ L.nb z 1 = par z ∧ 2 ≤ L.dg z ∧
    L.nb z 0 = L.alt z := by
  obtain ⟨h1, h2, h3, h4⟩ := L.alt_spec h.1
  have ha : L.alt z ∈ nbrs H z := (mem_nbrs H).mpr h2
  have c0 : L.cl z (L.alt z) = 0 := by unfold cl; rw [ite_eq_left h, ite_eq_left rfl]
  have c1 : L.cl z (par z) = 1 := by
    unfold cl; rw [ite_eq_left h, ite_eq_right h3.symm, ite_eq_left rfl]
  have hp : L.pt z (par z) = 1 := by
    refine Finset.card_eq_one.mpr ⟨L.alt z, ?_⟩
    ext x
    rw [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨-, hlt⟩
      by_contra hx
      have h5 := L.cl_le hlt
      have hxp : x ≠ par z := fun h' => by rw [h'] at hlt; exact lt_irrefl _ hlt
      rw [c1] at h5
      unfold cl at h5
      rw [ite_eq_left h, ite_eq_right hx, ite_eq_right hxp] at h5
      omega
    · rintro rfl
      exact ⟨ha, L.key_lt (by omega)⟩
  have hp0 : L.pt z (L.alt z) = 0 := by
    refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr ?_)
    intro x hx hlt
    have h5 := L.cl_le hlt
    rw [c0] at h5
    unfold cl at h5
    rw [ite_eq_left h] at h5
    split_ifs at h5 with h6
    · rw [h6] at hlt; exact lt_irrefl _ hlt
    · omega
    · omega
  refine ⟨hp, ?_, ?_, ?_⟩
  · rw [← hp]; exact L.nb_pt (L.par_nbr z)
  · have := rk_lt H L.key (L.par_nbr z)
    change L.pt z (par z) < _ at this
    change 2 ≤ (nbrs H z).card
    omega
  · rw [← hp0]; exact L.nb_pt ha

end LTree

end Labelling

/-! ## The count of the probes -/

section Count

variable {V : Type*} [Fintype V] {H : SimpleGraph V} {par : V → V} (L : LTree H par)

namespace LTree

/-- `v` has a child of kind `k`. -/
def Has (v : V) (k : ℕ) : Prop := ∃ u, IsChild par v u ∧ L.kind u = k

/-- The probes charged to `v`: its own (an unsaturated node without a swapped child), and those of
its leaf children and extended leaves. -/
def chi (v : V) : ℕ :=
  if L.kind v = 1 then (if v ∉ L.X ∧ ¬ L.Has v 5 then 1 else 0) +
    ((if L.Has v 4 then 1 else 0) + (if L.Has v 3 then 2 else 0)) else 0

/-- The tokens a child hands to its parent in the discharging argument. -/
def tok (v : V) : ℕ := if L.kind v = 4 ∨ L.kind v = 2 then 3 else if L.kind v = 3 then 6 else 0

/-- The unsaturated inner nodes without a bottom-layer child (the bonding nodes that pay). -/
def bond : Finset V :=
  Finset.univ.filter (fun v => v ∉ L.X ∧ L.kind v = 1 ∧ ¬ L.Has v 4 ∧ ¬ L.Has v 5)

theorem sum_tok_ge (v : V) (k m t : ℕ) (hk : ∀ u, L.kind u = k → L.tok u = t)
    (hm : m ≤ ((children par v).filter (fun u => L.kind u = k)).card) :
    m * t ≤ ∑ u ∈ (children par v).filter (fun u => L.kind u = k), L.tok u := by
  rw [Finset.sum_congr rfl (fun u hu => hk u (Finset.mem_filter.mp hu).2), Finset.sum_const,
    smul_eq_mul]
  exact Nat.mul_le_mul_right _ hm

theorem has_card {v : V} {k : ℕ} (h : L.Has v k) :
    1 ≤ ((children par v).filter (fun u => L.kind u = k)).card := by
  obtain ⟨u, hu, hk⟩ := h
  exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨mem_children.mpr hu, hk⟩⟩

/-- **The balance at one node.** -/
theorem balance (v : V) :
    4 * L.chi v + L.tok v + (if v ∈ L.X then 2 else 0) ≤
      3 + ∑ u ∈ children par v, L.tok u + (if v ∈ L.bond then 1 else 0) := by
  have t4 : ∀ u, L.kind u = 4 → L.tok u = 3 := fun u h => by simp [tok, h]
  have t3 : ∀ u, L.kind u = 3 → L.tok u = 6 := fun u h => by simp [tok, h]
  have hsplit : ∑ u ∈ (children par v).filter (fun u => L.kind u = 4), L.tok u +
      ∑ u ∈ (children par v).filter (fun u => L.kind u = 3), L.tok u ≤
      ∑ u ∈ children par v, L.tok u := by
    rw [← Finset.sum_union]
    · exact Finset.sum_le_sum_of_subset (Finset.union_subset (Finset.filter_subset _ _)
        (Finset.filter_subset _ _))
    · rw [Finset.disjoint_filter]
      intro u _ h h'
      omega
  have s4 : L.Has v 4 → 3 ≤ ∑ u ∈ (children par v).filter (fun u => L.kind u = 4), L.tok u :=
    fun h => by have := L.sum_tok_ge v 4 1 3 t4 (L.has_card h); omega
  have s3 : L.Has v 3 → 12 ≤ ∑ u ∈ (children par v).filter (fun u => L.kind u = 3), L.tok u :=
    fun h => by
      obtain ⟨u, hu, hk⟩ := h
      have := L.sum_tok_ge v 3 2 6 t3 (L.kind3_two hu hk)
      omega
  have hk := L.kind_mem v
  by_cases h1 : L.kind v = 1
  · have ht : L.tok v = 0 := by simp [tok, h1]
    rw [ht]
    unfold chi
    rw [ite_eq_left h1]
    by_cases hX : v ∈ L.X
    · rw [ite_eq_left hX, ite_eq_right (show ¬ (v ∉ L.X ∧ ¬ L.Has v 5) from fun h => h.1 hX)]
      split_ifs with a b <;> simp_all <;> omega
    · rw [ite_eq_right hX]
      have n3 : ¬ L.Has v 3 := by
        rintro ⟨u, hu, hk⟩
        exact hX (L.par_X hu (L.kind_eq3.mp hk).1.1 (by omega))
      rw [ite_eq_right n3]
      by_cases h5 : L.Has v 5
      · have n4 : ¬ L.Has v 4 := by
          obtain ⟨u, hu, hk⟩ := h5
          rintro ⟨u', hu', hk'⟩
          have := L.sw_alone hu hu' hk (by rintro rfl; omega)
          omega
        rw [ite_eq_right n4, ite_eq_right (show ¬ (v ∉ L.X ∧ ¬ L.Has v 5) from fun h => h.2 h5)]
        omega
      · rw [ite_eq_left (show v ∉ L.X ∧ ¬ L.Has v 5 from ⟨hX, h5⟩)]
        by_cases h4 : L.Has v 4
        · obtain ⟨u, hu, hk⟩ := h4
          have := L.sum_tok_ge v 4 2 3 t4 (L.leaf_sib hX h1 hu hk)
          split_ifs <;> omega
        · have hb : v ∈ L.bond := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hX, h1, h4, h5⟩
          rw [ite_eq_right h4, ite_eq_left hb]
          omega
  · have hX : v ∉ L.X := fun h => h1 (L.kind_X h)
    have hc : L.chi v = 0 := by unfold chi; rw [ite_eq_right h1]
    rw [hc, ite_eq_right hX]
    by_cases h3 : L.kind v = 3
    · have hE := (L.kind_eq3.mp h3).1
      obtain ⟨-, -, z, -, hz⟩ := id hE
      have hzc : z ∈ children par v := by rw [hz]; exact Finset.mem_singleton_self z
      have hz4 := (L.ext_child hE hzc).2.2.1.mpr h3
      have := s4 ⟨z, mem_children.mp hzc, hz4⟩
      rw [t3 v h3]
      omega
    · have : L.tok v ≤ 3 := by unfold tok; split_ifs <;> omega
      omega

/-- The bonding nodes that pay are at most twice as many as the saturated nodes, less one. -/
theorem card_bond : L.bond.card + 1 ≤ 2 * (Finset.univ.filter (· ∈ L.X)).card := by
  set XF : Finset V := Finset.univ.filter (· ∈ L.X)
  have hr : L.cert.r ∈ XF := Finset.mem_filter.mpr ⟨Finset.mem_univ _, L.root⟩
  have hsub : L.bond ⊆ XF.image par ∪ (XF.erase L.cert.r).image (fun x => par (par x)) := by
    intro v hv
    obtain ⟨-, hX, h1, h4, h5⟩ := Finset.mem_filter.mp hv
    obtain ⟨c, hc⟩ := (L.kind1 h1 hX).1
    have hc' := mem_children.mp hc
    have hcN : c ∈ nbh H L.X := by
      by_contra hcN
      rcases L.kind_low hcN with h | h
      · exact h4 ⟨c, hc', h⟩
      · exact h5 ⟨c, hc', h⟩
    rcases hcN with hcX | ⟨x, hx, hxc⟩
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcX⟩, hc'.1⟩)
    · rcases L.sat x hx c hxc with h | h
      · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, Finset.mem_erase.mpr
          ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩, ?_⟩)
        · rintro rfl
          apply hX
          rw [← hc'.1, h, L.cert.root]
          exact L.root
        · show par (par x) = v
          rw [← h, hc'.1]
      · exact absurd (hc'.1.symm.trans h ▸ hx) hX
  have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h2 := Finset.card_image_le (s := XF) (f := par)
  have h3 := Finset.card_image_le (s := XF.erase L.cert.r) (f := fun x => par (par x))
  rw [Finset.card_erase_of_mem hr] at h3
  have h4 : 0 < XF.card := Finset.card_pos.mpr ⟨_, hr⟩
  omega

/-- The tokens handed over do not include those of the second root. -/
theorem sum_children_tok :
    ∑ v, ∑ u ∈ children par v, L.tok u + L.tok (par L.cert.r) ≤ ∑ u, L.tok u := by
  set r₁ := par L.cert.r
  have h1 : ∀ v, ∑ u ∈ children par v, L.tok u ≤
      ∑ u ∈ Finset.univ.filter (fun u => par u = v), (if u = r₁ then 0 else L.tok u) := by
    intro v
    rw [Finset.sum_congr rfl (g := fun u => if u = r₁ then 0 else L.tok u)]
    · refine Finset.sum_le_sum_of_subset ?_
      intro u hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_children.mp hu).1⟩
    · intro u hu
      have hu := mem_children.mp hu
      rw [ite_eq_right]
      rintro rfl
      apply hu.2
      rw [← hu.1, L.cert.root]
  have h2 := Finset.sum_le_sum (s := Finset.univ) (fun v _ => h1 v)
  have h2 := h2.trans (le_of_eq (Finset.sum_fiberwise Finset.univ par
    (fun u => if u = r₁ then 0 else L.tok u)))
  have h3 : ∑ u, (if u = r₁ then 0 else L.tok u) + L.tok r₁ = ∑ u, L.tok u := by
    rw [← Finset.sum_erase_add Finset.univ L.tok (Finset.mem_univ r₁),
      ← Finset.sum_erase_add Finset.univ (fun u => if u = r₁ then 0 else L.tok u)
        (Finset.mem_univ r₁), ite_eq_left rfl, add_zero]
    congr 1
    exact Finset.sum_congr rfl (fun u hu => ite_eq_right (Finset.ne_of_mem_erase hu))
  omega

/-- **At most three quarters of the nodes pay a probe** ([Czyzowicz2012Periodic] Theorem 15):
the probes charged to the nodes, and the probe of the second root when it is a leaf. -/
theorem probes_le :
    4 * (∑ v, L.chi v + (if L.kind (par L.cert.r) = 4 then 1 else 0)) ≤ 3 * Fintype.card V := by
  have h1 := Finset.sum_le_sum (s := Finset.univ) (fun v _ => L.balance v)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul,
    ← Finset.sum_filter, Finset.card_univ] at h1
  have e1 : (Finset.univ.filter (fun v => v ∈ L.bond)).card = L.bond.card := by
    congr 1; ext; simp
  rw [e1] at h1
  have h2 := L.sum_children_tok
  have h3 := L.card_bond
  have h4 : L.kind (par L.cert.r) = 4 → L.tok (par L.cert.r) = 3 := fun h => by simp [tok, h]
  split_ifs with h
  · have := h4 h
    omega
  · omega

end LTree

end Count

/-! ## The automaton and its walk -/

/-- **The transition function** `f(s, i, d)` of the automaton (ports from `0`).  States: `0` go on
after an ordinary subtree; `1` try the next port; `2` try the first port of a node; `3`, `4`, `8`
come back from a probe (at a node without a visited child, at another node, at an extended leaf);
`5` go on after a leaf; `6`, `7` try the next port, expecting a leaf (`7`: the port `2`); `9` go on
after an extended leaf; `10` try the next port, expecting an extended leaf; `11` try its child;
`12`, `13` wake-up. -/
def pStep (s : Fin 14) (e : Option ℕ) (d : ℕ) : Fin 14 × ℕ :=
  match e with
  | none => (12, 0)
  | some i =>
    if s = 12 then (13, 0) else if s = 13 then (0, 0)
    else if s = 4 then (0, 0) else if s = 3 then (5, 0) else if s = 8 then (9, 0)
    else if i = 0 then
      (if s = 6 ∨ s = 7 then (5, 0) else if s = 11 then (8, 0)
       else if d = 1 then (0, 0) else if s = 10 then (11, 1) else (2, 1))
    else if s = 0 then (if i + 1 = d then (0, 0) else (1, i + 1))
    else if s = 5 then (if i + 1 = d then (0, 0) else if i = 1 then (7, i + 1) else (6, i + 1))
    else if s = 9 then (if i + 1 = d then (0, 0) else (10, i + 1))
    else if s = 2 ∨ s = 11 then (3, i)
    else if s = 7 then (8, i) else (4, i)

/-- The states in which a node entered through its port `0` is explored from scratch. -/
def Fresh (s : Fin 14) : Prop := s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 5 ∨ s = 9

theorem pStep_fresh {s : Fin 14} (hs : Fresh s) {d : ℕ} (hd : d ≠ 1) :
    pStep s (some 0) d = (2, 1) := by
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> simp [pStep, hd]

section Walk

variable {V : Type*} [Fintype V] {H : SimpleGraph V} {par : V → V} (L : LTree H par)

namespace LTree

/-- One move, on the triples (node, state, entry port). -/
def mv (c : V × Fin 14 × ℕ) : V × Fin 14 × ℕ :=
  (L.nb c.1 ((pStep c.2.1 (some c.2.2) (L.dg c.1)).2 % L.dg c.1),
    (pStep c.2.1 (some c.2.2) (L.dg c.1)).1,
    L.pt (L.nb c.1 ((pStep c.2.1 (some c.2.2) (L.dg c.1)).2 % L.dg c.1)) c.1)

/-- The agent has just left `v` to its parent, in state `s`. -/
def up (v : V) (s : Fin 14) : V × Fin 14 × ℕ := (par v, s, L.pt (par v) v)

theorem mv_eq {v : V} {s s' : Fin 14} {j q : ℕ} (h : pStep s (some j) (L.dg v) = (s', q))
    (hq : q < L.dg v) : L.mv (v, s, j) = (L.nb v q, s', L.pt (L.nb v q) v) := by
  unfold mv
  simp only [h, Nat.mod_eq_of_lt hq]

theorem mv_up {v : V} {s s' : Fin 14} {j : ℕ} (hv : ¬ L.Sw v)
    (h : pStep s (some j) (L.dg v) = (s', 0)) : L.mv (v, s, j) = L.up v s' := by
  rw [L.mv_eq h (L.dg_pos v), L.nb_zero hv]; rfl

theorem pt_back {v p} (hp : p < L.dg v) {u : V} (hu : L.nb v p = u) : L.pt v u = p := by
  rw [← hu]; exact (L.nb_spec hp).2

/-- Entering a child. -/
theorem mv_down {v : V} {s s' : Fin 14} {j p : ℕ} (hv : ¬ L.Sw v)
    (h : pStep s (some j) (L.dg v) = (s', p)) (h1 : 1 ≤ p) (h2 : p ≤ L.nc v)
    (hu : ¬ L.Sw (L.nb v p)) : L.mv (v, s, j) = (L.nb v p, s', 0) := by
  have hlt := L.nc_lt v
  rw [L.mv_eq h (by omega)]
  have h3 := L.pt_par hu
  rw [(L.nb_child hv h1 h2).1] at h3
  rw [h3]

/-- Entering a swapped child. -/
theorem mv_down_sw {v : V} {s s' : Fin 14} {j p : ℕ} (hv : ¬ L.Sw v)
    (h : pStep s (some j) (L.dg v) = (s', p)) (h1 : 1 ≤ p) (h2 : p ≤ L.nc v)
    (hu : L.Sw (L.nb v p)) : L.mv (v, s, j) = (L.nb v p, s', 1) := by
  have hlt := L.nc_lt v
  rw [L.mv_eq h (by omega)]
  have h3 := (L.sw_ports hu).1
  rw [(L.nb_child hv h1 h2).1] at h3
  rw [h3]

/-- Leaving a swapped leaf. -/
theorem mv_sw {z : V} {s s' : Fin 14} (hz : L.Sw z)
    (h : pStep s (some 1) (L.dg z) = (s', 1)) : L.mv (z, s, 1) = L.up z s' := by
  obtain ⟨-, h2, h3, -⟩ := L.sw_ports hz
  rw [L.mv_eq h (by omega), h2]; rfl

/-- **A probe**: over the first port after the children, and back. -/
theorem mv_probe {v : V} {s st st' : Fin 14} {j : ℕ} (hv : ¬ L.Sw v) (hX : v ∉ L.X)
    (h : pStep s (some j) (L.dg v) = (st, L.nc v + 1))
    (hst : ∀ i d, 1 ≤ i → pStep st (some i) d = (st', i)) :
    L.mv^[2] (v, s, j) = (v, st', L.nc v + 1) := by
  obtain ⟨h1, h2⟩ := L.probe hv hX
  obtain ⟨h3, h4⟩ := L.nb_spec h1
  have h5 : v ∈ nbrs H (L.nb v (L.nc v + 1)) := (mem_nbrs H).mpr ((mem_nbrs H).mp h3).symm
  show L.mv (L.mv (v, s, j)) = _
  rw [L.mv_eq h h1, L.mv_eq (hst _ _ h2) (rk_lt H L.key h5), L.nb_pt h5, h4]

/-- **A run** of `k` moves from `c` to `c'`, which visits the nodes of `U` and leaves each node of
kind `1` among them to its parent in state `0`. -/
def Run (c : V × Fin 14 × ℕ) (k : ℕ) (c' : V × Fin 14 × ℕ) (U : V → Prop) : Prop :=
  L.mv^[k] c = c' ∧ ∀ u, U u → (∃ i ≤ k, (L.mv^[i] c).1 = u) ∧
    (L.kind u = 1 → ∃ i ≤ k, L.mv^[i] c = L.up u 0)

variable {L} in
theorem Run.trans {c c' c'' : V × Fin 14 × ℕ} {k k' : ℕ} {U U' : V → Prop}
    (h : L.Run c k c' U) (h' : L.Run c' k' c'' U') :
    L.Run c (k + k') c'' (fun u => U u ∨ U' u) := by
  have hs : ∀ i, L.mv^[i + k] c = L.mv^[i] c' := fun i => by
    rw [Function.iterate_add_apply, h.1]
  refine ⟨by rw [Nat.add_comm, hs, h'.1], ?_⟩
  rintro u (hu | hu)
  · obtain ⟨⟨i, hi, e⟩, h2⟩ := h.2 u hu
    refine ⟨⟨i, by omega, e⟩, fun hk => ?_⟩
    obtain ⟨i, hi, e⟩ := h2 hk
    exact ⟨i, by omega, e⟩
  · obtain ⟨⟨i, hi, e⟩, h2⟩ := h'.2 u hu
    refine ⟨⟨i + k, by omega, by rw [hs]; exact e⟩, fun hk => ?_⟩
    obtain ⟨i, hi, e⟩ := h2 hk
    exact ⟨i + k, by omega, by rw [hs]; exact e⟩

variable {L} in
theorem Run.mono {c c' : V × Fin 14 × ℕ} {k : ℕ} {U U' : V → Prop} (h : L.Run c k c' U)
    (hU : ∀ u, U' u → U u) : L.Run c k c' U' := ⟨h.1, fun u hu => h.2 u (hU u hu)⟩

theorem run_none {c c' : V × Fin 14 × ℕ} {k : ℕ} (h : L.mv^[k] c = c') :
    L.Run c k c' (fun _ => False) := ⟨h, fun _ h => h.elim⟩

/-- A run that starts at a node of kind other than `1` visits it. -/
theorem run_self {v : V} {s : Fin 14} {j : ℕ} {c' : V × Fin 14 × ℕ} {k : ℕ}
    (h : L.mv^[k] (v, s, j) = c') (hv : L.kind v ≠ 1) :
    L.Run (v, s, j) k c' (fun u => u = v) := by
  refine ⟨h, ?_⟩
  rintro u rfl
  exact ⟨⟨0, Nat.zero_le _, rfl⟩, fun h => absurd h hv⟩

theorem not_sw {v : V} (h : L.kind v ≠ 5) : ¬ L.Sw v := fun h' => h (L.kind_eq5.mpr h')

/-! ### Leaves and extended leaves -/

/-- A leaf explored from scratch: one probe. -/
theorem leaf_run {l : V} (hl : L.kind l = 4) {s : Fin 14} (hs : Fresh s ∨ s = 10) :
    L.Run (l, s, 0) 3 (L.up l 5) (fun u => u = l) := by
  obtain ⟨hX, hc⟩ := L.kind4 hl
  have hS := L.not_sw (v := l) (by omega)
  have hn : L.nc l = 0 := by show (children par l).card = 0; rw [hc]; rfl
  have hd := (L.probe hS hX).1
  rw [hn] at hd
  have hd1 : L.dg l ≠ 1 := by omega
  have key : L.mv^[2] (l, s, 0) = (l, 3, L.nc l + 1) := by
    rcases hs with hs | rfl
    · refine L.mv_probe hS hX (st := 2) (by rw [pStep_fresh hs hd1, hn]) ?_
      intro i d hi
      simp [pStep, show i ≠ 0 by omega]
    · refine L.mv_probe hS hX (st := 11) (by rw [hn]; simp [pStep, hd1]) ?_
      intro i d hi
      simp [pStep, show i ≠ 0 by omega]
  refine L.run_self ?_ (by omega)
  show L.mv (L.mv^[2] (l, s, 0)) = _
  rw [key]
  exact L.mv_up hS (by simp [pStep])

/-- A leaf where a leaf is expected: no probe. -/
theorem leaf_run' {l : V} (hl : L.kind l = 4) {s : Fin 14} (hs : s = 6 ∨ s = 7) :
    L.Run (l, s, 0) 1 (L.up l 5) (fun u => u = l) := by
  refine L.run_self (L.mv_up (L.not_sw (by omega)) ?_) (by omega)
  rcases hs with rfl | rfl <;> simp [pStep]

/-- The data of an extended leaf. -/
theorem ext_data {v : V} (h : L.Ext v) : ∃ z, children par v = {z} ∧ L.nc v = 1 ∧
    L.nb v 1 = z ∧ par z = v ∧ L.pt v z = 1 ∧ ¬ L.Sw v ∧ v ∉ L.X ∧ 2 < L.dg v ∧
    (L.kind z = 4 ↔ L.kind v = 3) ∧ (L.kind z = 5 ↔ L.kind v = 2) := by
  obtain ⟨hN, hX, z, -, hc⟩ := id h
  have hS : ¬ L.Sw v := fun h' => h'.1 hN
  have hn : L.nc v = 1 := by show (children par v).card = 1; rw [hc]; rfl
  have h1 := L.nb_child hS (p := 1) le_rfl (by omega)
  have hz : L.nb v 1 = z := by
    have := mem_children.mpr h1; rwa [hc, Finset.mem_singleton] at this
  have hd := (L.probe hS hX).1
  have h2 := L.ext_child h (z := z) (by rw [hc]; exact Finset.mem_singleton_self z)
  exact ⟨z, hc, hn, hz, hz ▸ h1.1, L.pt_back (by omega) hz, hS, hX, by omega, h2.2.2⟩

/-- The nodes below an extended leaf. -/
theorem ext_cover {v z : V} (hc : children par v = {z}) (hz : children par z = ∅) :
    ∀ u ∈ L.cert.S v, u = v ∨ u = z := by
  intro u hu
  rcases L.cert.cover v u hu with h | ⟨x, hx, hux⟩
  · exact Or.inl h
  · have hx' : x = z := by have := mem_children.mpr hx; rwa [hc, Finset.mem_singleton] at this
    subst hx'
    rcases L.cert.cover x u hux with h | ⟨y, hy, -⟩
    · exact Or.inr h
    · have := mem_children.mpr hy; rw [hz] at this; exact absurd this (Finset.notMem_empty _)

/-- An extended leaf with a swapped child: no probe, and it looks like a leaf. -/
theorem extS_run {v : V} (h : L.kind v = 2) {s : Fin 14} (hs : Fresh s) :
    L.Run (v, s, 0) 3 (L.up v 5) (· ∈ L.cert.S v) := by
  obtain ⟨z, hc, hn, hz, hp, hpt, hS, hX, hd, -, h5⟩ := L.ext_data (L.kind_eq2.mp h).1
  have hz5 := h5.mpr h
  have hsw := L.kind_eq5.mp hz5
  have e1 : L.mv (v, s, 0) = (z, 2, 1) := by
    rw [L.mv_down_sw hS (pStep_fresh hs (by omega)) le_rfl (by omega) (hz ▸ hsw), hz]
  have e2 : L.mv (z, 2, 1) = (v, 3, 1) := by
    rw [L.mv_sw hsw (s' := 3) (by simp [pStep])]; unfold up; rw [hp, hpt]
  have e3 : L.mv (v, 3, 1) = L.up v 5 := L.mv_up hS (by simp [pStep])
  have r1 := L.run_self (k := 1) (v := v) (s := s) (j := 0) e1 (by omega)
  have r2 := L.run_self (k := 2) (v := z) (s := 2) (j := 1) (c' := L.up v 5)
    (show L.mv (L.mv _) = _ by rw [e2, e3]) (by omega)
  exact (r1.trans r2).mono (L.ext_cover hc (L.low z hsw.1))

/-- An extended leaf with an unswapped child, explored from scratch: two probes. -/
theorem extU_run {v : V} (h : L.kind v = 3) {s : Fin 14} (hs : Fresh s) :
    L.Run (v, s, 0) 7 (L.up v 9) (· ∈ L.cert.S v) := by
  obtain ⟨z, hc, hn, hz, hp, hpt, hS, hX, hd, h4, -⟩ := L.ext_data (L.kind_eq3.mp h).1
  have hz4 := h4.mpr h
  have e1 : L.mv (v, s, 0) = (z, 2, 0) := by
    rw [L.mv_down hS (pStep_fresh hs (by omega)) le_rfl (by omega)
      (hz ▸ L.not_sw (by omega)), hz]
  have r1 := L.run_self (k := 1) (v := v) (s := s) (j := 0) e1 (by omega)
  have r2 := L.leaf_run hz4 (s := 2) (Or.inl (by unfold Fresh; simp))
  have e2 : L.up z 5 = (v, 5, 1) := by unfold up; rw [hp, hpt]
  rw [e2] at r2
  have e3 : L.mv^[2] (v, 5, 1) = (v, 8, L.nc v + 1) := by
    refine L.mv_probe hS hX (st := 7) ?_ ?_
    · rw [hn]; simp [pStep, show 2 ≠ L.dg v by omega]
    · intro i d hi; simp [pStep, show i ≠ 0 by omega]
  have e4 : L.mv^[3] (v, 5, 1) = L.up v 9 := by
    show L.mv (L.mv^[2] _) = _
    rw [e3]; exact L.mv_up hS (by simp [pStep])
  exact ((r1.trans r2).trans (L.run_none e4)).mono
    (fun u hu => Or.inl (L.ext_cover hc (L.kind4 hz4).2 u hu))

/-- The same where an extended leaf is expected: no probe. -/
theorem extU_run' {v : V} (h : L.kind v = 3) :
    L.Run (v, 10, 0) 3 (L.up v 9) (· ∈ L.cert.S v) := by
  obtain ⟨z, hc, hn, hz, hp, hpt, hS, hX, hd, h4, -⟩ := L.ext_data (L.kind_eq3.mp h).1
  have hz4 := h4.mpr h
  have hzS := L.not_sw (v := z) (by omega)
  have e1 : L.mv (v, 10, 0) = (z, 11, 0) := by
    rw [L.mv_down hS (s' := 11) (p := 1) (by simp [pStep, show L.dg v ≠ 1 by omega]) le_rfl
      (by omega) (hz ▸ hzS), hz]
  have e2 : L.mv (z, 11, 0) = (v, 8, 1) := by
    rw [L.mv_up hzS (s' := 8) (by simp [pStep])]; unfold up; rw [hp, hpt]
  have e3 : L.mv (v, 8, 1) = L.up v 9 := L.mv_up hS (by simp [pStep])
  have r1 := L.run_self (k := 1) (v := v) (s := 10) (j := 0) e1 (by omega)
  have r2 := L.run_self (k := 2) (v := z) (s := 11) (j := 0) (c' := L.up v 9)
    (show L.mv (L.mv _) = _ by rw [e2, e3]) (by omega)
  exact (r1.trans r2).mono (L.ext_cover hc (L.kind4 hz4).2)

end LTree

end Walk

/-! ## The tour -/

section Tour

variable {V : Type*} [Fintype V] {H : SimpleGraph V} {par : V → V} (L : LTree H par)

namespace LTree

/-- The moves allotted to the subtree of `v`: two per node, and two per probe. -/
def W (v : V) : ℕ := ∑ x ∈ L.cert.S v, (2 + 2 * L.chi x)

theorem W_eq (v : V) : L.W v = (2 + 2 * L.chi v) + ∑ u ∈ children par v, L.W u := by
  have h : (L.cert.S v).val = v ::ₘ (children par v).val.bind (fun u => (L.cert.S u).val) := by
    apply Multiset.eq_of_le_of_card_le
    · rw [Multiset.le_iff_subset (L.cert.S v).nodup]
      intro x hx
      rcases L.cert.cover v x hx with rfl | ⟨u, hu, hxu⟩
      · exact Multiset.mem_cons_self _ _
      · exact Multiset.mem_cons_of_mem (Multiset.mem_bind.mpr ⟨u, mem_children.mpr hu, hxu⟩)
    · rw [Multiset.card_cons, Multiset.card_bind, Nat.add_comm]
      exact L.cert.card_le v
  unfold W
  rw [Finset.sum, h, Multiset.map_cons, Multiset.sum_cons, Multiset.map_bind, Multiset.sum_bind]
  rfl

theorem W_root : L.W L.cert.r + L.W (par L.cert.r) = 2 * Fintype.card V + 2 * ∑ v, L.chi v := by
  have h : (Finset.univ : Finset V).val =
      (L.cert.S L.cert.r).val + (L.cert.S (par L.cert.r)).val := by
    apply Multiset.eq_of_le_of_card_le
    · rw [Multiset.le_iff_subset Finset.univ.nodup]
      intro x _
      exact Multiset.mem_add.mpr (L.cert.root_cover x)
    · rw [Multiset.card_add]
      exact L.cert.root_card
  have h2 : ∑ v, (2 + 2 * L.chi v) = L.W L.cert.r + L.W (par L.cert.r) := by
    unfold W
    rw [Finset.sum, h, Multiset.map_add, Multiset.sum_add]
    rfl
  rw [← h2, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.card_univ,
    ← Finset.mul_sum]
  ring

theorem W_ge (v : V) : 2 ≤ L.W v := by rw [L.W_eq]; omega

theorem W_ext {v : V} (h : L.Ext v) : 4 ≤ L.W v := by
  obtain ⟨-, -, z, -, hc⟩ := h
  rw [L.W_eq, hc, Finset.sum_singleton]
  have := L.W_ge z
  omega

/-- The state in which the agent leaves a node of kind `k` to its parent. -/
def us (k : ℕ) : Fin 14 := if k = 1 then 0 else if k = 3 then 9 else 5

/-- The state in which it then tries the next port. -/
def nx (k p : ℕ) : Fin 14 := if k = 1 then 1 else if k = 3 then 10 else if p = 1 then 7 else 6

theorem pStep_us {k p d : ℕ} (hp : p ≠ 0) (hd : p + 1 ≠ d) :
    pStep (us k) (some p) d = (nx k p, p + 1) := by
  unfold us nx
  split_ifs <;> simp_all [pStep]

theorem pStep_us_end {k p d : ℕ} (hp : p ≠ 0) (hd : p + 1 = d) :
    pStep (us k) (some p) d = (0, 0) := by
  unfold us
  split_ifs <;> simp_all [pStep]

/-- **The Claim** at a node of kind `1`: entered through its port `0`, the agent leaves it to its
parent in state `0` within the moves allotted to its subtree. -/
def Exc (v : V) : Prop :=
  ∀ s, Fresh s → ∃ k, k + 1 ≤ L.W v ∧ L.Run (v, s, 0) k (L.up v 0) (· ∈ L.cert.S v)

theorem leaf_cover {l : V} (h : children par l = ∅) : ∀ u ∈ L.cert.S l, u = l := by
  intro u hu
  rcases L.cert.cover l u hu with h' | ⟨x, hx, -⟩
  · exact h'
  · have := mem_children.mpr hx; rw [h] at this; exact absurd this (Finset.notMem_empty _)

/-- An unswapped node explored from scratch. -/
theorem fresh_run {u : V} (ih : L.kind u = 1 → L.Exc u) (h5 : L.kind u ≠ 5) {s : Fin 14}
    (hs : Fresh s) : ∃ k, k + 1 ≤ L.W u +
        2 * (if L.kind u = 3 then 2 else if L.kind u = 4 then 1 else 0) ∧
      L.Run (u, s, 0) k (L.up u (us (L.kind u))) (· ∈ L.cert.S u) := by
  have hk := L.kind_mem u
  have hW := L.W_ge u
  rcases (show L.kind u = 1 ∨ L.kind u = 2 ∨ L.kind u = 3 ∨ L.kind u = 4 by omega) with
    h | h | h | h
  · obtain ⟨k, hk, hr⟩ := ih h s hs
    exact ⟨k, by omega, by rw [h]; exact hr⟩
  · have := L.W_ext (L.kind_eq2.mp h).1
    exact ⟨3, by omega, by rw [h]; exact L.extS_run h hs⟩
  · have := L.W_ext (L.kind_eq3.mp h).1
    exact ⟨7, by simp only [h, ↓reduceIte]; omega, by rw [h]; exact L.extU_run h hs⟩
  · refine ⟨3, by simp [h]; omega, ?_⟩
    rw [h]
    exact (L.leaf_run h (Or.inl hs)).mono (L.leaf_cover (L.kind4 h).2)

section Loop

variable (v : V) (s : Fin 14)

/-- The kind of the child behind the port `p`. -/
abbrev K (p : ℕ) : ℕ := L.kind (L.nb v p)

/-- The configuration at `v` after the child behind the port `p`. -/
def conf (p : ℕ) : V × Fin 14 × ℕ := if p = 0 then (v, s, 0) else (v, us (L.K v p), p)

/-- The probes paid in the subtrees behind the ports `1, …, p` in excess of their allotment. -/
def ee (p : ℕ) : ℕ := (if p ≠ 0 ∧ L.K v p = 4 then 1 else 0) +
  (if ∃ q, 1 ≤ q ∧ q ≤ p ∧ L.K v q = 3 then 2 else 0)

/-- The allotment of the subtrees behind the ports `1, …, p`. -/
def cW (p : ℕ) : ℕ := ∑ u ∈ (children par v).filter (fun u => L.pt v u ≤ p), L.W u

variable {v s}

theorem cW_succ (hv : ¬ L.Sw v) {p : ℕ} (hp : p + 1 ≤ L.nc v) :
    L.cW v (p + 1) = L.cW v p + L.W (L.nb v (p + 1)) := by
  have hc := L.nb_child hv (by omega) hp
  have hlt := L.nc_lt v
  have hpt := (L.nb_spec (v := v) (p := p + 1) (by omega)).2
  have e : (children par v).filter (fun u => L.pt v u ≤ p + 1) =
      insert (L.nb v (p + 1)) ((children par v).filter (fun u => L.pt v u ≤ p)) := by
    ext x
    rw [Finset.mem_insert, Finset.mem_filter, Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      rcases Nat.lt_or_ge p (L.pt v x) with h | h
      · left
        rw [show p + 1 = L.pt v x by omega]
        exact (L.nb_pt (L.child_nbr (mem_children.mp h1))).symm
      · exact Or.inr ⟨h1, h⟩
    · rintro (rfl | ⟨h1, h2⟩)
      · exact ⟨mem_children.mpr hc, by omega⟩
      · exact ⟨h1, by omega⟩
  unfold cW
  rw [e, Finset.sum_insert, Nat.add_comm]
  intro h
  have := (Finset.mem_filter.mp h).2
  omega

/-- **The loop** over the children of `v` ([Czyzowicz2012Periodic] Section 6). -/
theorem loop (hv : ¬ L.Sw v) (hs : Fresh s)
    (ih : ∀ u, IsChild par v u → L.kind u = 1 → L.Exc u) :
    ∀ p, p ≤ L.nc v → (∀ q, 1 ≤ q → q ≤ p → L.K v q ≠ 5) →
      ∃ k, k ≤ L.cW v p + 2 * L.ee v p ∧ L.Run (v, s, 0) k (L.conf v s p)
        (fun u => ∃ x, IsChild par v x ∧ L.pt v x ≤ p ∧ u ∈ L.cert.S x) := by
  intro p
  induction p with
  | zero =>
    intro _ _
    refine ⟨0, Nat.zero_le _, rfl, ?_⟩
    rintro u ⟨x, hx, h0, -⟩
    have := (L.pt_child hv hx).1
    omega
  | succ p ihp =>
    intro hp h5
    obtain ⟨k, hk, hrun⟩ := ihp (by omega) (fun q h1 h2 => h5 q h1 (by omega))
    have hlt := L.nc_lt v
    set u := L.nb v (p + 1) with hu
    have hc : IsChild par v u := L.nb_child hv (by omega) hp
    have hpt : L.pt v u = p + 1 := L.pt_back (by omega) rfl
    have hk5 : L.kind u ≠ 5 := h5 (p + 1) (by omega) le_rfl
    have hkm := L.kind_mem u
    have hup : ∀ s', L.up u s' = (v, s', p + 1) := fun s' => by unfold up; rw [hc.1, hpt]
    have hconf : L.conf v s (p + 1) = L.up u (us (L.kind u)) := by
      rw [hup]; unfold conf; rw [ite_eq_right (Nat.succ_ne_zero p)]
    -- entering the child
    have hent : ∃ st, L.mv (L.conf v s p) = (u, st, 0) ∧
        ((p = 0 ∧ st = 2) ∨ (p ≠ 0 ∧ st = nx (L.K v p) p)) := by
      by_cases h0 : p = 0
      · subst h0
        refine ⟨2, ?_, Or.inl ⟨rfl, rfl⟩⟩
        unfold conf
        rw [ite_eq_left rfl]
        exact L.mv_down hv (pStep_fresh hs (by omega)) le_rfl hp (L.not_sw hk5)
      · refine ⟨nx (L.K v p) p, ?_, Or.inr ⟨h0, rfl⟩⟩
        unfold conf
        rw [ite_eq_right h0]
        exact L.mv_down hv (pStep_us h0 (by omega)) (by omega) hp (L.not_sw hk5)
    obtain ⟨st, he, hst⟩ := hent
    -- the kinds so far
    have h3m : (∃ q, 1 ≤ q ∧ q ≤ p ∧ L.K v q = 3) → p ≠ 0 ∧ 3 ≤ L.K v p := by
      rintro ⟨q, h1, h2, h3⟩
      exact ⟨by omega, h3 ▸ L.kind_mono hv h1 h2 (by omega)⟩
    have h3s : (∃ q, 1 ≤ q ∧ q ≤ p ∧ L.K v q = 3) → ∃ q, 1 ≤ q ∧ q ≤ p + 1 ∧ L.K v q = 3 := by
      rintro ⟨q, h1, h2, h3⟩
      exact ⟨q, h1, by omega, h3⟩
    have h3u : L.kind u = 3 → ∃ q, 1 ≤ q ∧ q ≤ p + 1 ∧ L.K v q = 3 := fun h =>
      ⟨p + 1, by omega, le_rfl, h⟩
    have hWu := L.W_ge u
    -- the run in the child
    have hchild : ∃ k', k' + 1 + 2 * L.ee v p ≤ L.W u + 2 * L.ee v (p + 1) ∧
        L.Run (u, st, 0) k' (L.up u (us (L.kind u))) (· ∈ L.cert.S u) := by
      have e2 : L.ee v (p + 1) = (if L.kind u = 4 then 1 else 0) +
          (if ∃ q, 1 ≤ q ∧ q ≤ p + 1 ∧ L.K v q = 3 then 2 else 0) := by
        unfold ee; simp [hu]
      by_cases hA : p = 0 ∨ L.K v p = 1
      · have hf : Fresh st := by
          rcases hst with ⟨-, rfl⟩ | ⟨h0, rfl⟩
          · unfold Fresh; simp
          · unfold nx; rw [ite_eq_left (hA.resolve_left h0)]; unfold Fresh; simp
        have h30 : ¬ ∃ q, 1 ≤ q ∧ q ≤ p ∧ L.K v q = 3 := fun h => by
          have := h3m h; omega
        have e1 : L.ee v p = 0 := by
          unfold ee
          rw [ite_eq_right h30, ite_eq_right (by omega)]
        obtain ⟨k', hk', hr'⟩ := L.fresh_run (ih u hc) hk5 hf
        refine ⟨k', ?_, hr'⟩
        rw [e1, e2]
        by_cases h3 : L.kind u = 3
        · rw [ite_eq_left (h3u h3)]
          rw [ite_eq_left h3] at hk'
          omega
        · rw [ite_eq_right h3] at hk'
          omega
      · push Not at hA
        obtain ⟨h0, hK1⟩ := hA
        have hst' : st = nx (L.K v p) p := by
          rcases hst with ⟨h, -⟩ | ⟨-, h⟩
          · exact absurd h h0
          · exact h
        have hmono : L.K v p ≤ L.kind u := L.kind_mono hv (by omega) (Nat.le_succ p) hp
        have hc' : IsChild par v (L.nb v p) := L.nb_child hv (by omega) (by omega)
        have hne : L.nb v p ≠ u := fun h => by
          have := L.pt_back (v := v) (p := p) (by omega) h
          omega
        have hKm := L.kind_mem (L.nb v p)
        have hKu : L.K v p = 2 → L.kind u = 4 := fun h => by
          by_contra h4
          exact hne (L.ext_sib hc' hc h (by omega))
        have e1 : L.ee v p = (if L.K v p = 4 then 1 else 0) +
            (if ∃ q, 1 ≤ q ∧ q ≤ p ∧ L.K v q = 3 then 2 else 0) := by
          unfold ee; simp [h0]
        have hle : (if ∃ q, 1 ≤ q ∧ q ≤ p ∧ L.K v q = 3 then 2 else 0) ≤
            (if ∃ q, 1 ≤ q ∧ q ≤ p + 1 ∧ L.K v q = 3 then 2 else 0) := by
          split_ifs with a b
          · exact le_rfl
          · exact absurd (h3s a) b
          · omega
          · exact le_rfl
        by_cases h4 : L.kind u = 4
        · rw [e1, e2, ite_eq_left h4, h4]
          have hcov := L.leaf_cover (L.kind4 h4).2
          by_cases h3 : L.K v p = 3
          · refine ⟨3, ?_, (L.leaf_run h4 (Or.inr ?_)).mono hcov⟩
            · rw [ite_eq_right (show ¬ L.K v p = 4 by omega)]; omega
            · rw [hst', h3]; rfl
          · refine ⟨1, ?_, (L.leaf_run' h4 ?_).mono hcov⟩
            · split_ifs at hle ⊢ <;> omega
            · rw [hst']; unfold nx
              rw [ite_eq_right hK1, ite_eq_right h3]
              split_ifs
              · exact Or.inr rfl
              · exact Or.inl rfl
        · have h3 : L.K v p = 3 := by
            have : L.K v p ≠ 2 := fun h => h4 (hKu h)
            change 1 ≤ L.K v p ∧ L.K v p ≤ 5 at hKm
            omega
          have h3' : L.kind u = 3 := by omega
          have hW4 := L.W_ext (L.kind_eq3.mp h3').1
          refine ⟨3, ?_, ?_⟩
          · rw [e1, e2, ite_eq_right (show ¬ L.K v p = 4 by omega), ite_eq_right h4]; omega
          · rw [h3', hst', h3]; exact L.extU_run' h3'
    obtain ⟨k', hk', hr'⟩ := hchild
    have r1 := L.run_none (k := 1) (c := L.conf v s p) (c' := (u, st, 0)) he
    refine ⟨k' + 1 + k, ?_, ?_⟩
    · rw [L.cW_succ hv hp, ← hu]; omega
    · rw [hconf, show k' + 1 + k = k + 1 + k' by omega]
      refine ((hrun.trans r1).trans hr').mono ?_
      rintro y ⟨x, hx, h1, h2⟩
      rcases Nat.lt_or_ge p (L.pt v x) with h | h
      · right
        have : x = u := by
          rw [hu, show p + 1 = L.pt v x by omega]
          exact (L.nb_pt (L.child_nbr hx)).symm
        exact this ▸ h2
      · exact Or.inl (Or.inl ⟨x, hx, h, h2⟩)

end Loop

theorem exc_of_ih {v : V} (h1 : L.kind v = 1)
    (ih : ∀ u, IsChild par v u → L.kind u = 1 → L.Exc u) : L.Exc v := by
  intro s hs
  have hv := L.not_sw (v := v) (by omega)
  have hlt := L.nc_lt v
  -- it is enough to come back to the parent, over the subtrees of all children
  suffices h : ∃ k, k + 1 ≤ L.W v ∧ L.Run (v, s, 0) k (L.up v 0)
      (fun u => ∃ x, IsChild par v x ∧ u ∈ L.cert.S x) by
    obtain ⟨k, hk, hr⟩ := h
    refine ⟨k, hk, hr.1, fun u hu => ?_⟩
    rcases L.cert.cover v u hu with rfl | hx
    · exact ⟨⟨0, Nat.zero_le _, rfl⟩, fun _ => ⟨k, le_rfl, hr.1⟩⟩
    · exact hr.2 u hx
  have hW := L.W_eq v
  have hchi : L.chi v = (if v ∉ L.X ∧ ¬ L.Has v 5 then 1 else 0) +
    ((if L.Has v 4 then 1 else 0) + (if L.Has v 3 then 2 else 0)) := by
    unfold chi; rw [ite_eq_left h1]
  by_cases h5 : L.Has v 5
  · -- the last child is a swapped leaf
    obtain ⟨z, hz, hz5⟩ := h5
    obtain ⟨hX, h2⟩ := L.sw_sib h1 hz hz5
    change 2 ≤ L.nc v at h2
    have hzp := L.pt_child hv hz
    have hzn : L.nb v (L.pt v z) = z := L.nb_pt (L.child_nbr hz)
    have hoth : ∀ q, 1 ≤ q → q ≤ L.nc v → q ≠ L.pt v z → L.K v q = 1 := fun q a b c =>
      L.sw_alone hz (L.nb_child hv a b) hz5 (fun h => c (L.pt_back (by omega) h).symm)
    have hlast : L.pt v z = L.nc v := by
      by_contra hne
      have a := hoth (L.nc v) (by omega) le_rfl (fun h => hne h.symm)
      have b := L.kind_mono hv hzp.1 hzp.2 le_rfl
      rw [hzn, hz5] at b
      change 5 ≤ L.K v (L.nc v) at b
      omega
    obtain ⟨m, hm⟩ : ∃ m, L.nc v = m + 1 := ⟨L.nc v - 1, by omega⟩
    have hK : ∀ q, 1 ≤ q → q ≤ m → L.K v q = 1 := fun q a b => hoth q a (by omega) (by omega)
    obtain ⟨k, hk, hr⟩ := L.loop hv hs ih m (by omega) (fun q a b => by rw [hK q a b]; decide)
    have hee : L.ee v m = 0 := by
      unfold ee
      rw [ite_eq_right, ite_eq_right]
      · rintro ⟨q, a, b, c⟩; rw [hK q a b] at c; omega
      · rintro ⟨a, c⟩; rw [hK m (by omega) le_rfl] at c; omega
    have hzm : L.nb v (m + 1) = z := by rw [← hm, ← hlast]; exact hzn
    have hsw := L.kind_eq5.mp hz5
    have e1 : L.mv (L.conf v s m) = (z, 1, 1) := by
      unfold conf
      rw [ite_eq_right (show m ≠ 0 by omega), hK m (by omega) le_rfl,
        L.mv_down_sw hv (pStep_us (by omega) (by omega)) (by omega) (by omega) (hzm ▸ hsw), hzm]
      rfl
    have e2 : L.mv (z, 1, 1) = (v, 4, L.nc v) := by
      rw [L.mv_sw hsw (s' := 4) (by simp [pStep])]; unfold up; rw [hz.1, hlast]
    have e3 : L.mv (v, 4, L.nc v) = L.up v 0 := L.mv_up hv (by simp [pStep])
    have r1 := L.run_none (k := 1) (c := L.conf v s m) e1
    have r2 := L.run_self (k := 2) (v := z) (s := 1) (j := 1) (c' := L.up v 0)
      (show L.mv (L.mv _) = _ by rw [e2, e3]) (by omega)
    have hall : L.cW v (L.nc v) = ∑ u ∈ children par v, L.W u := by
      unfold cW
      rw [Finset.filter_true_of_mem (fun u hu => (L.pt_child hv (mem_children.mp hu)).2)]
    have hcs := L.cW_succ hv (p := m) (by omega)
    rw [← hm, hall, hm, hzm] at hcs
    have := L.W_ge z
    refine ⟨k + 1 + 2, by omega, ((hr.trans r1).trans r2).mono ?_⟩
    rintro y ⟨x, hx, hy⟩
    by_cases hxz : x = z
    · subst hxz
      exact Or.inr (L.leaf_cover (L.low x hsw.1) y hy)
    · refine Or.inl (Or.inl ⟨x, hx, ?_, hy⟩)
      have a := L.pt_child hv hx
      by_contra hc
      apply hxz
      rw [← hzn, hlast, show L.nc v = L.pt v x by omega]
      exact (L.nb_pt (L.child_nbr hx)).symm
  · have hK5 : ∀ q, 1 ≤ q → q ≤ L.nc v → L.K v q ≠ 5 := fun q a b c =>
      h5 ⟨_, L.nb_child hv a b, c⟩
    obtain ⟨k, hk, hr⟩ := L.loop hv hs ih (L.nc v) le_rfl hK5
    have hall : L.cW v (L.nc v) = ∑ u ∈ children par v, L.W u := by
      unfold cW
      rw [Finset.filter_true_of_mem (fun u hu => (L.pt_child hv (mem_children.mp hu)).2)]
    have hee : L.ee v (L.nc v) ≤
        (if L.Has v 4 then 1 else 0) + (if L.Has v 3 then 2 else 0) := by
      unfold ee
      refine Nat.add_le_add ?_ ?_
      · split_ifs with a b
        · exact le_rfl
        · exact absurd ⟨_, L.nb_child hv (by omega) le_rfl, a.2⟩ b
        · omega
        · exact le_rfl
      · split_ifs with a b
        · exact le_rfl
        · obtain ⟨q, a1, a2, a3⟩ := a
          exact absurd ⟨_, L.nb_child hv a1 a2, a3⟩ b
        · omega
        · exact le_rfl
    have hcov : ∀ u, (∃ x, IsChild par v x ∧ u ∈ L.cert.S x) →
        ∃ x, IsChild par v x ∧ L.pt v x ≤ L.nc v ∧ u ∈ L.cert.S x := by
      rintro u ⟨x, hx, hu⟩
      exact ⟨x, hx, (L.pt_child hv hx).2, hu⟩
    by_cases hX : v ∈ L.X
    · -- a saturated node: no port is left
      have hd := L.dg_X hX
      have e1 : L.mv (L.conf v s (L.nc v)) = L.up v 0 := by
        unfold conf
        split_ifs with h0
        · refine L.mv_up hv ?_
          rw [hd, h0]
          rcases hs with rfl | rfl | rfl | rfl | rfl <;> simp [pStep]
        · exact L.mv_up hv (pStep_us_end h0 hd.symm)
      have r1 := L.run_none (k := 1) (c := L.conf v s (L.nc v)) e1
      exact ⟨k + 1, by omega, (hr.trans r1).mono (fun u hu => Or.inl (hcov u hu))⟩
    · -- an unsaturated node: one probe
      have hd := (L.probe hv hX).1
      have hn : 1 ≤ L.nc v := Finset.card_pos.mpr (L.kind1 h1 hX).1
      have hlc := L.nb_child hv hn le_rfl
      have hst : ∃ st, nx (L.K v (L.nc v)) (L.nc v) = st ∧ (st = 1 ∨ st = 6) := by
        refine ⟨_, rfl, ?_⟩
        have hkm := L.kind_mem (L.nb v (L.nc v))
        have h5' := hK5 _ hn le_rfl
        have h2 : L.K v (L.nc v) ≠ 2 := fun h =>
          hX (L.par_X hlc (L.kind_eq2.mp h).1.1
            (fun h' => by change L.K v _ = 1 at h'; omega))
        have h3 : L.K v (L.nc v) ≠ 3 := fun h =>
          hX (L.par_X hlc (L.kind_eq3.mp h).1.1
            (fun h' => by change L.K v _ = 1 at h'; omega))
        unfold nx
        by_cases hk1 : L.K v (L.nc v) = 1
        · rw [ite_eq_left hk1]; exact Or.inl rfl
        · have hk4 : L.K v (L.nc v) = 4 := by
            change 1 ≤ L.K v _ ∧ L.K v _ ≤ 5 at hkm; omega
          have h6 : 2 ≤ L.nc v :=
            (L.leaf_sib hX h1 hlc hk4).trans (Finset.card_le_card (Finset.filter_subset _ _))
          rw [ite_eq_right hk1, ite_eq_right h3, ite_eq_right (by omega)]
          exact Or.inr rfl
      obtain ⟨st, hst, hst'⟩ := hst
      have e1 : L.mv^[2] (L.conf v s (L.nc v)) = (v, 4, L.nc v + 1) := by
        unfold conf
        rw [ite_eq_right (by omega)]
        refine L.mv_probe hv hX (st := st) ?_ ?_
        · rw [← hst]; exact pStep_us (by omega) (by omega)
        · intro i d hi
          rcases hst' with rfl | rfl <;> simp [pStep, show i ≠ 0 by omega]
      have e2 : L.mv^[3] (L.conf v s (L.nc v)) = L.up v 0 := by
        show L.mv (L.mv^[2] _) = _
        rw [e1]; exact L.mv_up hv (by simp [pStep])
      rw [ite_eq_left (show v ∉ L.X ∧ ¬ L.Has v 5 from ⟨hX, h5⟩)] at hchi
      exact ⟨k + 3, by omega, (hr.trans (L.run_none e2)).mono (fun u hu => Or.inl (hcov u hu))⟩

/-- **The Claim** at every node of kind `1`, by induction on the subtree. -/
theorem exc : ∀ N v, (L.cert.S v).card ≤ N → L.kind v = 1 → L.Exc v := by
  intro N
  induction N with
  | zero =>
    intro v hv
    have := Finset.card_pos.mpr ⟨v, L.cert.self_mem v⟩
    omega
  | succ N ih =>
    intro v hv h1
    refine L.exc_of_ih h1 (fun u hu hk => ih u ?_ hk)
    have h1 := L.cert.card_le v
    have h2 : (L.cert.S u).card ≤ ∑ u' ∈ children par v, (L.cert.S u').card :=
      Finset.single_le_sum (f := fun u' => (L.cert.S u').card) (fun _ _ => Nat.zero_le _)
        (mem_children.mpr hu)
    omega

/-! ### The closed walk -/

theorem r₁_nbh : par L.cert.r ∈ nbh H L.X := Or.inr ⟨_, L.root, L.cert.adj _⟩

/-- **The closed walk**: from the root edge back to it within `35n/10 − 2` moves, over every node,
and leaving every node of kind `1` to its parent in state `0`. -/
theorem closed_walk : ∃ k, 0 < k ∧ k ≤ 35 * Fintype.card V / 10 - 2 ∧
    L.mv^[k] (par L.cert.r, 0, 0) = (par L.cert.r, 0, 0) ∧
    ∀ u, (∃ i, (L.mv^[i] (par L.cert.r, 0, 0)).1 = u) ∧
      (L.kind u = 1 → ∃ i, L.mv^[i] (par L.cert.r, 0, 0) = L.up u 0) := by
  set r := L.cert.r with hr
  set r₁ := par r with hr₁
  have hrr : par r₁ = r := L.cert.root
  have hkr : L.kind r = 1 := L.kind_X L.root
  have hk5 : L.kind r₁ ≠ 5 := fun h => (L.kind_eq5.mp h).1 L.r₁_nbh
  have hk3 : L.kind r₁ ≠ 3 := fun h => by
    have := (L.kind_eq3.mp h).2.1.2
    rw [hrr] at this
    exact this rfl
  have u1 : ∀ s, L.up r₁ s = (r, s, 0) := fun s => by
    have := L.pt_par (L.not_sw (v := r) (by omega))
    unfold up; rw [hrr]; rw [← hr₁] at this; rw [this]
  have u0 : L.up r 0 = (r₁, 0, 0) := by
    have := L.pt_par (L.not_sw hk5)
    rw [hrr] at this
    unfold up; rw [← hr₁, this]
  have f0 : Fresh 0 := Or.inl rfl
  obtain ⟨k1, hk1, hr1⟩ := L.fresh_run (u := r₁) (L.exc _ _ le_rfl) hk5 f0
  rw [u1] at hr1
  have hf : Fresh (us (L.kind r₁)) := by
    unfold us Fresh; split_ifs <;> simp
  obtain ⟨k0, hk0, hr0⟩ := L.exc _ r le_rfl hkr _ hf
  rw [u0] at hr0
  have hrun := hr1.trans hr0
  have hW := L.W_root
  have hP := L.probes_le
  rw [← hr, ← hr₁] at hW hP
  rw [ite_eq_right hk3] at hk1
  have hk0' : k0 ≠ 0 := by
    rintro rfl
    have h1 : r = r₁ := congrArg Prod.fst hr0.1
    exact (L.cert.adj r).ne h1
  refine ⟨k1 + k0, by omega, by omega, hrun.1, fun u => ?_⟩
  obtain ⟨⟨i, -, hi⟩, h2⟩ := hrun.2 u (L.cert.root_cover u).symm
  refine ⟨⟨i, hi⟩, fun hk => ?_⟩
  obtain ⟨i, -, hi⟩ := h2 hk
  exact ⟨i, hi⟩

/-! ### Waking up -/

theorem par_nbh (v : V) : par v ∈ nbh H L.X := by
  by_contra h
  have hc := L.low _ h
  have hv : v = par (par v) := by
    by_contra hne
    have : v ∈ children par (par v) := mem_children.mpr ⟨rfl, hne⟩
    rw [hc] at this
    exact absurd this (Finset.notMem_empty _)
  rcases L.ends (par v) (by rw [← hv]) with h' | h'
  · exact h (h' ▸ Or.inl L.root)
  · exact h (h' ▸ L.r₁_nbh)

theorem nb0_nbh (v : V) : L.nb v 0 ∈ nbh H L.X := by
  by_cases hv : L.Sw v
  · rw [(L.sw_ports hv).2.2.2]; exact (L.alt_spec hv.1).1
  · rw [L.nb_zero hv]; exact L.par_nbh v

/-- **The wake-up phase leads to the closed walk**, from every start node. -/
theorem wake (v₀ : V) (j : ℕ) :
    ∃ m, L.mv^[m] (L.nb v₀ 0, 12, j) = (par L.cert.r, 0, 0) := by
  obtain ⟨k, hk0, -, hper, hall⟩ := L.closed_walk
  set u₁ := L.nb v₀ 0
  have h1N : u₁ ∈ nbh H L.X := L.nb0_nbh v₀
  have h1 : ¬ L.Sw u₁ := fun h => h.1 h1N
  set u₂ := par u₁ with hu₂
  have h2N : u₂ ∈ nbh H L.X := L.par_nbh u₁
  have h2 : ¬ L.Sw u₂ := fun h => h.1 h2N
  have e : L.mv^[2] (u₁, 12, j) = L.up u₂ 0 := by
    show L.mv (L.mv _) = _
    rw [L.mv_up h1 (s' := 13) (by simp [pStep])]
    exact L.mv_up h2 (by simp [pStep])
  suffices h : ∃ m, L.mv^[m] (L.up u₂ 0) = (par L.cert.r, 0, 0) by
    obtain ⟨m, hm⟩ := h
    exact ⟨m + 2, by rw [Function.iterate_add_apply, e, hm]⟩
  by_cases hk : L.kind u₂ = 1
  · obtain ⟨i, hi⟩ := (hall u₂).2 hk
    refine ⟨k * i - i, ?_⟩
    have hle : i ≤ k * i := Nat.le_mul_of_pos_left _ hk0
    rw [← hi, ← Function.iterate_add_apply, Nat.sub_add_cancel hle]
    exact (Function.IsPeriodicPt.mul_const (show Function.IsPeriodicPt L.mv k _ from hper) i).eq
  · have hnc : ¬ IsChild par u₂ u₁ := by
      intro hc
      have hc' := mem_children.mpr hc
      have hkm := L.kind_mem u₂
      have h5 : L.kind u₂ ≠ 5 := fun h => h2 (L.kind_eq5.mp h)
      by_cases h4 : L.kind u₂ = 4
      · rw [(L.kind4 h4).2] at hc'; exact absurd hc' (Finset.notMem_empty _)
      · have hE : L.Ext u₂ := by
          rcases (show L.kind u₂ = 2 ∨ L.kind u₂ = 3 by omega) with h | h
          · exact (L.kind_eq2.mp h).1
          · exact (L.kind_eq3.mp h).1
        exact (L.ext_child hE hc').1 h1N
    have h12 : u₁ = par u₂ := by
      by_contra hne
      exact hnc ⟨rfl, hne⟩
    rcases L.ends u₂ (by rw [← h12]) with h' | h'
    · exact absurd (h' ▸ L.kind_X L.root) hk
    · have hkr : L.kind L.cert.r = 1 := L.kind_X L.root
      have hsr := L.not_sw (v := L.cert.r) (by omega)
      obtain ⟨m, -, hm⟩ := L.exc _ L.cert.r le_rfl hkr 0 (Or.inl rfl)
      refine ⟨m, ?_⟩
      have a : L.up u₂ 0 = (L.cert.r, 0, 0) := by
        have := L.pt_par hsr
        unfold up; rw [h', L.cert.root, this]
      have b : L.up L.cert.r 0 = (par L.cert.r, 0, 0) := by
        have := L.pt_par (v := par L.cert.r) (h' ▸ h2)
        rw [L.cert.root] at this
        unfold up; rw [this]
      rw [a, hm.1, b]

end LTree

end Tour

/-! ## The algorithm in the model -/

/-- The key of the designer's labelling on the instance: the key of some layered spanning tree. -/
def dpKey (w : GraphAgentInstance) : Fin w.n → Fin w.n → ℕ :=
  if h : ∃ par : Fin w.n → Fin w.n, Nonempty (LTree w.H par) then
    (Classical.choice (Classical.choose_spec h)).key else fun _ u => u.val

theorem dpKey_inj (w : GraphAgentInstance) (v : Fin w.n) : Function.Injective (dpKey w v) := by
  unfold dpKey
  split
  · exact LTree.key_inj _ v
  · exact Fin.val_injective

/-- **The designer's labelling.** -/
def dpPorts : PortChoice where
  relabel w := rankPG w.H (dpKey w) (dpKey_inj w) w.D (nbrs_card_le w)
  compat w := rankPG_compat w.H (dpKey w) (dpKey_inj w) w.D (nbrs_card_le w)

/-- **The automaton**, with 14 states. -/
def dpAuto : PortAutomaton where
  states := 14
  states_pos := by norm_num
  step := pStep

/-- **The algorithm** of [Czyzowicz2012Periodic] Theorem 15. -/
def dp : DPAlgo := ⟨dpPorts, dpAuto⟩

section Engine

variable {w : GraphAgentInstance}

/-- A triple (node, state, entry port) as a configuration. -/
def emb (hD : 0 < w.D) (c : Fin w.n × Fin 14 × ℕ) : Conf dp w :=
  (c.1, c.2.1, some ⟨c.2.2 % w.D, Nat.mod_lt _ hD⟩)

theorem nbrAt_congr {V : Type*} [Fintype V] (H : SimpleGraph V) {k k' : V → V → ℕ} (h : k = k')
    (hk : ∀ v, Function.Injective (k v)) (hk' : ∀ v, Function.Injective (k' v)) (v : V) (p : ℕ) :
    nbrAt H k hk v p = nbrAt H k' hk' v p := by subst h; rfl

variable {par : Fin w.n → Fin w.n} (L : LTree w.H par) (hk : dpKey w = L.key) (hD : 0 < w.D)

include hk in
/-- A move of the model from a configuration whose output is known. -/
theorem move_out (c : Conf dp w) (o : Fin 14 × ℕ)
    (ho : pStep c.2.1 (c.2.2.map Fin.val) (L.dg c.1) = o) :
    move dp w c = emb hD (L.nb c.1 (o.2 % L.dg c.1), o.1,
      L.pt (L.nb c.1 (o.2 % L.dg c.1)) c.1) := by
  have hn : ∀ v p, nbrAt w.H (dpKey w) (dpKey_inj w) v p = L.nb v p :=
    nbrAt_congr w.H hk _ _
  have hr : ∀ u v, rk w.H (dpKey w) u v = L.pt u v := fun u v => by rw [hk]
  have hout : output dp w c = o := ho
  unfold move
  split
  · rename_i h
    have hex : (exitPort dp w c h).val = o.2 % L.dg c.1 := by
      show (output dp w c).2 % (nbrs w.H c.1).card = _
      rw [hout]
    have hnb : nbrAt w.H (dpKey w) (dpKey_inj w) c.1 (exitPort dp w c h).val =
        L.nb c.1 (o.2 % L.dg c.1) := by rw [hn, hex]
    refine Prod.ext hnb (Prod.ext (show (output dp w c).1 = o.1 by rw [hout]) ?_)
    show some _ = some _
    congr 1
    apply Fin.ext
    show rk w.H (dpKey w) (nbrAt w.H (dpKey w) (dpKey_inj w) c.1 (exitPort dp w c h).val) c.1 %
      w.D = _
    rw [hnb, hr]
  · rename_i h
    exact absurd (L.dg_pos c.1) h

include hk in
theorem move_emb (c : Fin w.n × Fin 14 × ℕ) (hc : c.2.2 < w.D) :
    move dp w (emb hD c) = emb hD (L.mv c) := by
  refine move_out L hk hD (emb hD c) _ ?_
  show pStep c.2.1 (some (c.2.2 % w.D)) (L.dg c.1) = _
  rw [Nat.mod_eq_of_lt hc]

theorem mv_valid (c : Fin w.n × Fin 14 × ℕ) : (L.mv c).2.2 < w.D := by
  have h1 := (L.nb_spec (v := c.1)
    (Nat.mod_lt (pStep c.2.1 (some c.2.2) (L.dg c.1)).2 (L.dg_pos c.1))).1
  exact (rk_lt w.H L.key ((mem_nbrs w.H).mpr ((mem_nbrs w.H).mp h1).symm)).trans_le
    (nbrs_card_le w _)

include hk in
theorem iter_emb (c : Fin w.n × Fin 14 × ℕ) (hc : c.2.2 < w.D) (t : ℕ) :
    (move dp w)^[t] (emb hD c) = emb hD (L.mv^[t] c) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    refine move_emb L hk hD _ ?_
    cases t with
    | zero => exact hc
    | succ t => rw [Function.iterate_succ_apply']; exact mv_valid L _

include L hk hD in
/-- **[Czyzowicz2012Periodic] Theorem 15 on a graph with a layered spanning tree.** -/
theorem cycle_bound_explores :
    (∀ v₀ : Fin w.n, cycleLength dp w v₀ ≤ 35 * w.n / 10 - 2) ∧ Explores dp w := by
  obtain ⟨k, hk0, hkn, hper, hall⟩ := L.closed_walk
  rw [Fintype.card_fin] at hkn
  set c₀ : Fin w.n × Fin 14 × ℕ := (par L.cert.r, 0, 0)
  have hP : Function.IsPeriodicPt (move dp w) k (emb hD c₀) := by
    show (move dp w)^[k] (emb hD c₀) = emb hD c₀
    rw [iter_emb L hk hD c₀ hD, hper]
  -- every run reaches the closed walk
  have hon : ∀ v₀ : Fin w.n, ∃ m, orbit dp w v₀ m = emb hD c₀ := by
    intro v₀
    obtain ⟨m, hm⟩ := L.wake v₀ (L.pt (L.nb v₀ 0) v₀)
    have h1 : move dp w (startConf dp w v₀) = emb hD (L.nb v₀ 0, 12, L.pt (L.nb v₀ 0) v₀) := by
      have := move_out L hk hD (startConf dp w v₀) (12, 0) rfl
      rw [Nat.zero_mod] at this
      exact this
    have hv : L.pt (L.nb v₀ 0) v₀ < w.D := by
      have h2 := (L.nb_spec (v := v₀) (L.dg_pos v₀)).1
      exact (rk_lt w.H L.key ((mem_nbrs w.H).mpr ((mem_nbrs w.H).mp h2).symm)).trans_le
        (nbrs_card_le w _)
    refine ⟨m + 1, ?_⟩
    unfold orbit
    rw [Function.iterate_succ_apply, h1, iter_emb L hk hD _ hv, hm]
  constructor
  · intro v₀
    obtain ⟨m, hm⟩ := hon v₀
    have hpos := cycleLength_pos dp w v₀
    have hcs : cycleStart dp w v₀ = (move dp w)^[cycleLength dp w v₀ * m +
        Fintype.card (Conf dp w) - m] (emb hD c₀) := by
      have hle : m ≤ cycleLength dp w v₀ * m := Nat.le_mul_of_pos_left _ hpos
      rw [← hm, ← orbit_add, Nat.sub_add_cancel (by omega), ← iterate_cycleStart]
      exact ((isPeriodicPt_cycleLength dp w v₀).mul_const m).eq.symm
    have hper' : Function.IsPeriodicPt (move dp w) k (cycleStart dp w v₀) := by
      rw [hcs]; exact hP.apply_iterate _
    exact (hper'.minimalPeriod_le hk0).trans hkn
  · intro v₀ u t
    obtain ⟨m, hm⟩ := hon v₀
    obtain ⟨i, hi⟩ := (hall u).1
    have hle : t ≤ k * t := Nat.le_mul_of_pos_left _ hk0
    refine ⟨i + k * t + m, by omega, ?_⟩
    show (orbit dp w v₀ (i + k * t + m)).1 = u
    rw [orbit_add, hm, Function.iterate_add_apply, (hP.mul_const t).eq, iter_emb L hk hD c₀ hD]
    exact hi

end Engine

/-- **The one-node graph**: the agent stays, and the cycle has length `1 = ⌊35/10⌋ − 2`. -/
theorem one_node (w : GraphAgentInstance) (hn : w.n = 1) :
    (∀ v₀ : Fin w.n, cycleLength dp w v₀ ≤ 35 * w.n / 10 - 2) ∧ Explores dp w := by
  have hsub : ∀ u v : Fin w.n, u = v :=
    fun u v => Fin.ext (by have := u.isLt; have := v.isLt; omega)
  have hstay : ∀ c : Conf dp w, ¬ 0 < (dp.ports.relabel w).degree c.1 := by
    intro c h
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < (nbrs w.H c.1).card from h)
    rw [mem_nbrs, hsub u c.1] at hu
    exact hu.ne rfl
  have hmove : ∀ c : Conf dp w, move dp w c = (c.1, (output dp w c).1, c.2.2) := by
    intro c
    unfold move
    rw [dite_eq_right (hstay c)]
  have h1 : ∀ v₀ t, orbit dp w v₀ (t + 1) = (v₀, (12 : Fin 14), none) := by
    intro v₀ t
    induction t with
    | zero => exact hmove (startConf dp w v₀)
    | succ t ih =>
      show (move dp w)^[t + 1 + 1] _ = _
      rw [Function.iterate_succ_apply']
      change move dp w (orbit dp w v₀ (t + 1)) = _
      rw [ih]
      exact hmove _
  constructor
  · intro v₀
    have hcard : 0 < Fintype.card (Conf dp w) := Fintype.card_pos_iff.mpr ⟨startConf dp w v₀⟩
    have hp : Function.IsPeriodicPt (move dp w) 1 (cycleStart dp w v₀) := by
      show (move dp w)^[1] (cycleStart dp w v₀) = cycleStart dp w v₀
      rw [iterate_cycleStart, Nat.add_comm, h1]
      unfold cycleStart
      rw [show Fintype.card (Conf dp w) = Fintype.card (Conf dp w) - 1 + 1 by omega, h1]
    have := hp.minimalPeriod_le Nat.one_pos
    unfold cycleLength
    omega
  · intro v₀ u t
    exact ⟨t, le_rfl, hsub _ _⟩

/-- **[Czyzowicz2012Periodic] Theorem 15 on every admitted instance**: the period is at most
`⌊35n/10⌋ − 2`, and the agent explores the graph periodically from every start node. -/
theorem admitted_bound (w : GraphAgentInstance)
    (hw : parts_designer_ports.instanceOk axes_designer_ports w) :
    period dp w ≤ 35 * w.n / 10 - 2 ∧ Explores dp w := by
  have hconn : w.H.Connected := hw.2.2.2.2.2.2.1 trivial
  have hcyc : (∀ v₀ : Fin w.n, cycleLength dp w v₀ ≤ 35 * w.n / 10 - 2) ∧ Explores dp w := by
    by_cases hn : w.n = 1
    · exact one_node w hn
    · obtain ⟨v⟩ := hconn.nonempty
      have hv := v.isLt
      have h2 : 2 ≤ w.n := by omega
      have : Nontrivial (Fin w.n) := Fin.nontrivial_iff_two_le.mpr h2
      obtain ⟨r₁, hr₁⟩ := hconn.preconnected.exists_adj_of_nontrivial v
      have h : ∃ par : Fin w.n → Fin w.n, Nonempty (LTree w.H par) := exists_ltree hconn v r₁ hr₁
      have hk : dpKey w = (Classical.choice (Classical.choose_spec h)).key := by
        unfold dpKey; rw [dite_eq_left h]
      have hD : 0 < w.D := ((Classical.choice (Classical.choose_spec h)).dg_pos v).trans_le
        (nbrs_card_le w v)
      exact cycle_bound_explores _ hk hD
  exact ⟨Finset.sup_le (fun v₀ _ => hcyc.1 v₀), hcyc.2⟩

/-! ## The survey's rows -/

open MobilityMatters.Survey.Dispersion.PathInstance in
/-- The path of two nodes with one agent is an admitted instance (the inhabitation guard). -/
theorem path_admitted : model_designer_ports.admits dp (pathInst 0 1 le_rfl) := by
  have hconn : (SimpleGraph.pathGraph 2).Connected := SimpleGraph.pathGraph_connected 1
  refine ⟨rfl, ?_⟩
  dsimp only [Parts.instanceOk]
  refine ⟨?_, trivial, ?_, ⟨le_rfl, le_rfl, fun _ => rfl⟩, trivial, hconn, fun _ => hconn,
    fun _ u v huv => huv.symm, ?_, ?_, rfl, LabelSpaceOk.of_zero _ _ rfl⟩
  · exact (le_rfl : (1 : ℕ) ≤ 1)
  · intro i
    exact i.isLt
  · exact (le_rfl : (1 : ℕ) ≤ 1)
  · exact (inferInstance : Countable (Fin 2))

/-- The algorithm `dp` meets every period bound that is at least `⌊35n/10⌋ − 2`, with constant
memory. -/
theorem claim_of_le (f : model_designer_ports.World → ℕ)
    (hf : ∀ w : GraphAgentInstance, 35 * w.n / 10 - 2 ≤ f w) :
    ClaimT model_designer_ports Bound.finite Bound.finite (Bound.bigO (fun _ => 1))
      (Bound.atMost f) := by
  refine ⟨dp, 0, ⟨⟨_, (Covers_finite _ _ _ _).mpr path_admitted⟩, trivial,
    ⟨Nat.clog 2 14, fun w _ => ?_⟩, ⟨fun w hw => ?_, fun w _ => ?_⟩, fun w hw => ?_⟩⟩
  · show Nat.clog 2 14 ≤ Nat.clog 2 14 * 1 + Nat.clog 2 14
    omega
  · exact (admitted_bound w ((Covers_finite _ _ _ _).mp hw).2).1.trans (hf w)
  · exact modelDesignerPorts_timeBounded _ _ _ _ _
  · have hadm := (Covers_finite _ _ _ _).mp hw
    exact ⟨hadm.1, (admitted_bound w hadm.2).2⟩

/-- **[Czyzowicz2012Periodic] Theorem 15**: period at most `3.5n − 2` with constant memory. -/
theorem obligation_Czyzowicz2012Periodic_designer_ports_2 :
    Claims.exploration.obligation_Czyzowicz2012Periodic_designer_ports_2_at_model :=
  claim_of_le _ (fun _ => le_rfl)

/-- **[Gasieniec2008Periodic] Theorem 2**: period at most `3.75n − 2` with constant memory, by the
better algorithm of [Czyzowicz2012Periodic]. -/
theorem obligation_Gasieniec2008Periodic_designer_ports_1 :
    Claims.exploration.obligation_Gasieniec2008Periodic_designer_ports_1_at_model :=
  claim_of_le _ (fun w => by
    show 35 * w.n / 10 - 2 ≤ 375 * w.n / 100 - 2
    omega)

/-- **The upper half of the survey's memory optimality**: constant memory suffices for a period of
at most `3.5n − 2`. -/
theorem obligation_optimal_memory_designer_ports_upper :
    Claims.exploration.obligation_optimal_memory_designer_ports_upper_at_model :=
  claim_of_le _ (fun _ => le_rfl)

end MobilityMatters.Survey.Exploration.Rows.DesignerPortsPeriod
