module

public import MobilityMatters.Formalization.Framework.Real
public import MobilityMatters.Assemble.OnlineExploration.WeightedCycles
public import MobilityMatters.Formalization.Claims.OnlineExploration.Planar
public import MobilityMatters.Formalization.Claims.OnlineExploration.MinorFree
public import MobilityMatters.Formalization.Claims.OnlineExploration.General

@[expose] public section

/-!
# Online exploration of planar, minor-free and general weighted graphs: the family models (task #152)

New, hand-written, additive module (Step-1 contract of 4 Dec 2026, approved by the coordinator's
ruling of 6 Dec 2026).  It reuses the engine of task #727
(`Assemble/OnlineExploration/WeightedCycles.lean`): a finite connected simple graph on `Fin n`
with distinct labels, weights `≥ 0` and a start `s`, revealed on visiting; a deterministic online
algorithm; `travelled` (`ALG`), `opt` (`OPT`, the least closed walk from `s` through every node) and
`ratio = ALG/OPT`.  No second engine is written.

Sources: [Kalyanasundaram1994Constructing] pp.125-126 and Thm 3.4 p.131 (planar weighted graphs, no
triangle inequality, `n` unknown, neighbours and edge lengths learned on visit; Shortcut is
16-competitive); [Baligacs2026Lower] Thm 1 p.2 (ratio `≥ 4` for deterministic algorithms, even on
subcubic planar graphs; supremum reading, Observation 3 p.4); [Baligacs2026Exploration] Thm 1 p.2 /
Cor 11 p.6 (constant ratio on `H`-minor-free graphs).

## Graph classes (Mathlib has neither minors nor planarity)

* `MinorModel H G` / `IsMinor H G`: branch sets, one per node of `H`, pairwise disjoint, each
  inducing a connected subgraph of `G`, with an edge of `G` between the branch sets of every edge of
  `H`.  `MinorFree H G := ¬ IsMinor H G`.
* `Planar G := MinorFree K5 G ∧ MinorFree K33 G`.  **This combinatorial definition replaces
  embeddability in the plane** (Wagner 1937 for finite graphs); its equivalence with embeddability
  is **not proved here**.
* `Subcubic G`: every node has at most three neighbours (stated with finsets, so that no
  decidability instance is baked into the class; `subcubic_iff_degree` gives `G.degree v ≤ 3`).

## The models

`familyModel A C`: World = the engine's `Instance`, Algo = the engine's deterministic `Algorithm`,
Solves = `Explores` (all nodes visited and back at the start), one agent, no colours, no memory
bound; `admits _ I := Adm C I = C I ∧ 0 < opt I` (the `OPT = 0` reading of #727: such instances
are excluded); **`cost` is the strict ratio `ALG/OPT` on the admitted instances and `0` elsewhere**
(`familyCost`), because `RBound.holds` and `RNeeds` range over every world, not only the admitted
ones: with the mask, `RClaim … (RBound.atMost ρ)` bounds the ratio on the class only, and every
witness of `RNeeds` with `r - ε > 0` is an admitted instance of the class (`rneeds_witness_adm`).
`time = ⌈cost⌉₊`.  Models: `model_planar`, `model_subcubic_planar` (the witness class of
[Baligacs2026Lower] Thm 1), `model_minor_free H`, `model_general`.

## Table: source → Lean name → status

| source | Lean name | status |
|---|---|---|
| minors by branch sets (contract item 2) | `MinorModel`, `IsMinor`, `MinorFree` | DEFINED |
| minor relation is reflexive / transitive | `IsMinor.refl`, `IsMinor.trans` | PROVED |
| a minor has at most as many nodes | `IsMinor.card_le` | PROVED |
| planarity (Wagner form, NOT proved equivalent to embeddability) | `Planar`, `K5`, `K33` | DEFINED |
| `K5`, `K3,3` are not planar | `not_planar_K5`, `not_planar_K33` | PROVED |
| item 2(a) subcubic planar ⊆ planar | `subcubicPlanar_planar` | PROVED |
| item 2(b) planar ⇒ `H`-minor-free for non-planar `H` | `Planar.minorFree_of_not_planar` | PROVED |
| subcubic, degree form | `Subcubic`, `subcubic_iff_degree` | DEFINED / PROVED |
| family model over #727's engine (contract item 3) | `familyModel`, `familyCost`, `Adm` | DEFINED |
| strict ratio reading `cost ≤ ρ ↔ ALG ≤ ρ·OPT` on admitted instances | `familyCost_le_iff` | PROVED |
| RNeeds witnesses are admitted (the mask) | `rneeds_witness_adm` | PROVED |
| item 4 transfer to a larger class | `RNeeds.mono_class` | PROVED |
| item 4 consequences (from the hypothesis R2) | `rneeds_planar_of_subcubic`, `rneeds_minorFree_of_subcubic`, `rneeds_general_of_subcubic` | PROVED (CONDITIONAL: on R2 as a hypothesis) |
| R4 best ratio, `4 ≤ bestRatio ≤ 16` from R1, R2 | `bestRatio`, `bestRatio_bounds`, `bestRatio_planar_of_rows` | PROVED (CONDITIONAL: on R1, R2 as hypotheses) |
| non-vacuity: an admitted instance in each class | `planar_nonvacuous`, `subcubicPlanar_nonvacuous`, `minorFree_nonvacuous` (`H` with ≥ 4 nodes), `general_nonvacuous` | PROVED |
| R1 [Kalyanasundaram1994Constructing] Thm 3.4 p.131, ratio ≤ 16 | (statement text for the coordinator's 2b) | NOT STATED here |
| R2 [Baligacs2026Lower] Thm 1 p.2, ratio ≥ 4 on subcubic planar | (statement text for the 2b) | NOT STATED here |
| MF1 [Baligacs2026Exploration] Thm 1 p.2 / Cor 11 p.6 | (statement text for the 2b) | NOT STATED here |
| a solving algorithm on planar / general graphs | — | GAP: #727 proves only `clockwise` on cycles; none is proved here |

No competitive-ratio theorem (16, 4, O(1)) is claimed in this file.
-/

namespace MobilityMatters.Survey.OnlineExploration.Common

open MobilityMatters.Formalization
open MobilityMatters.Assemble.OnlineExploration.WeightedCycles

/-! ## Minors by branch sets -/

section Minor

variable {W V X : Type}

/-- **A minor model of `H` in `G`**: a branch set of nodes of `G` for each node of `H`; the branch
sets induce connected subgraphs of `G` (in particular they are nonempty), are pairwise disjoint, and
every edge of `H` is realised by an edge of `G` between the two branch sets. -/
structure MinorModel (H : SimpleGraph W) (G : SimpleGraph V) where
  branch : W → Set V
  connected : ∀ a, (G.induce (branch a)).Connected
  disjoint : Pairwise fun a b => Disjoint (branch a) (branch b)
  adj : ∀ a b, H.Adj a b → ∃ x ∈ branch a, ∃ y ∈ branch b, G.Adj x y

/-- **`H` is a minor of `G`**. -/
def IsMinor (H : SimpleGraph W) (G : SimpleGraph V) : Prop := Nonempty (MinorModel H G)

/-- **`G` has no `H` minor**. -/
def MinorFree (H : SimpleGraph W) (G : SimpleGraph V) : Prop := ¬ IsMinor H G

/-- The inclusion of induced subgraphs. -/
def inclHom (G : SimpleGraph V) {s t : Set V} (h : s ⊆ t) : G.induce s →g G.induce t where
  toFun v := ⟨v.1, h v.2⟩
  map_rel' hv := hv

/-- Reachability in an induced subgraph persists when the vertex set grows. If `s ⊆ t` (`hst`), the induced subgraph `G.induce s` is connected (`hs`), and `x` and `y` lie in `s` (`hx`, `hy`), then the images of `x` and `y` in `G.induce t` are reachable there, via the inclusion `inclHom G hst`. -/
theorem reach_in {G : SimpleGraph V} {s t : Set V} (hst : s ⊆ t) (hs : (G.induce s).Connected)
    {x y : V} (hx : x ∈ s) (hy : y ∈ s) :
    (G.induce t).Reachable ⟨x, hst hx⟩ ⟨y, hst hy⟩ :=
  (hs.preconnected ⟨x, hx⟩ ⟨y, hy⟩).map (inclHom G hst)

/-- Walking along `H` inside `S` moves between branch sets inside their union. -/
theorem walk_reach {H : SimpleGraph W} {G : SimpleGraph V} (S : Set W) (B : W → Set V)
    (U : Set V) (hBU : ∀ a ∈ S, B a ⊆ U) (hB : ∀ a, (G.induce (B a)).Connected)
    (hadj : ∀ a b, H.Adj a b → ∃ x ∈ B a, ∃ y ∈ B b, G.Adj x y) {a b : S}
    (p : (H.induce S).Walk a b) :
    ∀ {x y : V} (hx : x ∈ B a) (hy : y ∈ B b),
      (G.induce U).Reachable ⟨x, hBU a a.2 hx⟩ ⟨y, hBU b b.2 hy⟩ := by
  induction p with
  | @nil u =>
    intro x y hx hy
    exact reach_in (hBU u u.2) (hB u) hx hy
  | @cons u c w h p ih =>
    intro x y hx hy
    have h' : H.Adj u.1 c.1 := h
    obtain ⟨x', hx', y', hy', hxy⟩ := hadj _ _ h'
    have e : (G.induce U).Adj ⟨x', hBU u u.2 hx'⟩ ⟨y', hBU c c.2 hy'⟩ := hxy
    exact ((reach_in (hBU u u.2) (hB u) hx hx').trans e.reachable).trans (ih hy' hy)

/-- **Every graph is a minor of itself** (singleton branch sets). -/
theorem IsMinor.refl (G : SimpleGraph V) : IsMinor G G := by
  refine ⟨⟨fun a => {a}, fun a => ?_, fun a b hab => Set.disjoint_singleton.2 hab,
    fun a b h => ⟨a, Set.mem_singleton a, b, Set.mem_singleton b, h⟩⟩⟩
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨⟨a, Set.mem_singleton a⟩, ?_⟩
  rintro ⟨b, hb⟩
  have hba : b = a := Set.mem_singleton_iff.1 hb
  subst hba
  exact SimpleGraph.Reachable.refl _

/-- **Minor transitivity** (contract item 2(b)): a minor of a minor is a minor; the branch set of a
node `k` of `K` is the union of the `G`-branch sets of the `H`-branch set of `k`. -/
theorem IsMinor.trans {K : SimpleGraph X} {H : SimpleGraph W} {G : SimpleGraph V}
    (h1 : IsMinor K H) (h2 : IsMinor H G) : IsMinor K G := by
  obtain ⟨m1⟩ := h1
  obtain ⟨m2⟩ := h2
  let U : X → Set V := fun k => {x | ∃ a ∈ m1.branch k, x ∈ m2.branch a}
  have hBU : ∀ k, ∀ a ∈ m1.branch k, m2.branch a ⊆ U k := fun k a ha x hx => ⟨a, ha, hx⟩
  refine ⟨⟨U, fun k => ?_, ?_, ?_⟩⟩
  · obtain ⟨⟨a0, ha0⟩⟩ := (m1.connected k).nonempty
    obtain ⟨⟨x0, hx0⟩⟩ := (m2.connected a0).nonempty
    refine (SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨⟨x0, hBU k a0 ha0 hx0⟩, ?_⟩
    rintro ⟨y, a, ha, hy⟩
    obtain ⟨p⟩ := (m1.connected k).preconnected ⟨a0, ha0⟩ ⟨a, ha⟩
    exact walk_reach (m1.branch k) m2.branch (U k) (hBU k) m2.connected m2.adj p hx0 hy
  · intro k k' hkk'
    refine Set.disjoint_left.2 ?_
    rintro x ⟨a, ha, hxa⟩ ⟨a', ha', hxa'⟩
    by_cases h : a = a'
    · subst h
      exact Set.disjoint_left.1 (m1.disjoint hkk') ha ha'
    · exact Set.disjoint_left.1 (m2.disjoint h) hxa hxa'
  · intro k k' hk
    obtain ⟨a, ha, a', ha', haa⟩ := m1.adj k k' hk
    obtain ⟨x, hx, y, hy, hxy⟩ := m2.adj a a' haa
    exact ⟨x, ⟨a, ha, hx⟩, y, ⟨a', ha', hy⟩, hxy⟩

/-- **A minor has at most as many nodes**: the branch sets are nonempty and disjoint. -/
theorem IsMinor.card_le [Fintype W] [Fintype V] {H : SimpleGraph W} {G : SimpleGraph V}
    (h : IsMinor H G) : Fintype.card W ≤ Fintype.card V := by
  obtain ⟨m⟩ := h
  have pick : ∀ a, ∃ x, x ∈ m.branch a := fun a => by
    obtain ⟨⟨x, hx⟩⟩ := (m.connected a).nonempty
    exact ⟨x, hx⟩
  choose f hf using pick
  refine Fintype.card_le_of_injective f fun a b hab => ?_
  by_contra hne
  exact Set.disjoint_left.1 (m.disjoint hne) (hf a) (by rw [hab]; exact hf b)

/-- A graph with fewer nodes than `H` has no `H`-minor. If `Fintype.card V < Fintype.card W` (`h`), then `MinorFree H G`, i.e. `¬ IsMinor H G`: a minor would satisfy `Fintype.card W ≤ Fintype.card V` by `IsMinor.card_le`, contradicting `h`. -/
theorem minorFree_of_card_lt [Fintype W] [Fintype V] {H : SimpleGraph W} {G : SimpleGraph V}
    (h : Fintype.card V < Fintype.card W) : MinorFree H G :=
  fun hm => absurd hm.card_le (by omega)

/-! ## Planarity (Wagner form) and subcubic graphs -/

/-- `K5`, the complete graph on five nodes. -/
abbrev K5 : SimpleGraph (Fin 5) := ⊤

/-- `K3,3`. -/
abbrev K33 : SimpleGraph (Fin 3 ⊕ Fin 3) := completeBipartiteGraph (Fin 3) (Fin 3)

/-- **Planar, in Wagner's form**: no `K5` minor and no `K3,3` minor.  This combinatorial
definition replaces embeddability in the plane; their equivalence (Wagner 1937, finite graphs) is
not proved here. -/
def Planar (G : SimpleGraph V) : Prop := MinorFree K5 G ∧ MinorFree K33 G

/-- **Subcubic**: every node has at most three neighbours. -/
def Subcubic (G : SimpleGraph V) : Prop :=
  ∀ v : V, ∀ s : Finset V, (∀ x ∈ s, G.Adj v x) → s.card ≤ 3

/-- The finset form of `Subcubic` is equivalent to the degree bound. For a graph `G` on a finite type `V` with decidable adjacency, `Subcubic G` holds iff every node `v` has `G.degree v ≤ 3`; the finset form is stated without a decidability hypothesis, while `degree` and `neighborFinset` require one. -/
theorem subcubic_iff_degree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Subcubic G ↔ ∀ v, G.degree v ≤ 3 := by
  constructor
  · intro h v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact h v _ fun x hx => (G.mem_neighborFinset v x).1 hx
  · intro h v s hs
    calc s.card ≤ (G.neighborFinset v).card :=
          Finset.card_le_card fun x hx => (G.mem_neighborFinset v x).2 (hs x hx)
      _ = G.degree v := G.card_neighborFinset_eq_degree v
      _ ≤ 3 := h v

/-- `K5` is not planar in the Wagner form `Planar`: `Planar K5` would require `MinorFree K5 K5`, but `K5` is a minor of itself by `IsMinor.refl`. -/
theorem not_planar_K5 : ¬ Planar K5 := fun h => h.1 (IsMinor.refl K5)

/-- `K33` is not planar in the Wagner form `Planar`: `Planar K33` would require `MinorFree K33 K33`, but `K33` is a minor of itself by `IsMinor.refl`. -/
theorem not_planar_K33 : ¬ Planar K33 := fun h => h.2 (IsMinor.refl K33)

/-- **Contract item 2(b)**: a planar graph has no minor `H` for a non-planar `H`. -/
theorem Planar.minorFree_of_not_planar {H : SimpleGraph W} (hH : ¬ Planar H) {G : SimpleGraph V}
    (hG : Planar G) : MinorFree H G := by
  intro hHG
  by_cases h5 : IsMinor K5 H
  · exact hG.1 (h5.trans hHG)
  · have h33 : IsMinor K33 H := by
      by_contra h33
      exact hH ⟨h5, h33⟩
    exact hG.2 (h33.trans hHG)

/-- Every graph on at most four nodes is planar in the Wagner form. If `Fintype.card V ≤ 4` (`h`), then `Planar G`: a `K5`-minor would need at least five nodes and a `K33`-minor at least six, both contradicting `h` by `IsMinor.card_le`. -/
theorem planar_of_card_le [Fintype V] (G : SimpleGraph V) (h : Fintype.card V ≤ 4) : Planar G := by
  refine ⟨fun hm => ?_, fun hm => ?_⟩
  · have := hm.card_le
    simp only [Fintype.card_fin] at this
    omega
  · have := hm.card_le
    simp only [Fintype.card_sum, Fintype.card_fin] at this
    omega

/-- Every graph on at most four nodes is subcubic. If `Fintype.card V ≤ 4` (`h`), then `Subcubic G`: the neighbours of any node `v` form a finset of nodes distinct from `v`, hence a subset of `Finset.univ.erase v`, which has card at most three. -/
theorem subcubic_of_card_le [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (h : Fintype.card V ≤ 4) : Subcubic G := by
  intro v s hs
  have h1 : s ⊆ Finset.univ.erase v := fun x hx =>
    Finset.mem_erase.2 ⟨(G.ne_of_adj (hs x hx)).symm, Finset.mem_univ x⟩
  have h2 := Finset.card_le_card h1
  rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ] at h2
  omega

end Minor

/-! ## The family model over the engine of #727 -/

/-- **Admitted in the class `C`**: in the class and `OPT > 0` (the `OPT = 0` reading of #727). -/
def Adm (C : Instance → Prop) (I : Instance) : Prop := C I ∧ 0 < opt I

open Classical in
/-- **The cost**: the strict ratio `ALG/OPT` on the admitted instances of the class, `0` elsewhere
(so that `RBound.holds` and `RNeeds`, which range over every world, read the class only). -/
noncomputable def familyCost (C : Instance → Prop) (A : Algorithm) (I : Instance) : ℝ :=
  if Adm C I then ratio A I else 0

/-- **The model of a class `C` of weighted graphs revealed on visiting**: deterministic agent,
goal = visit every node and return to the start, cost = `ALG/OPT` on the admitted instances. -/
noncomputable def familyModel (assumptions : Assumptions) (C : Instance → Prop) : Model where
  assumptions := assumptions
  World := Instance
  Algo := Algorithm
  goal A I := Explores A I
  Solves A I := Explores A I
  team _ := 1
  size I := I.n
  edges I := Nat.card I.G.edgeSet
  degree I := Finset.univ.sup fun v => Nat.card (I.G.neighborSet v)
  agents _ := 1
  colours _ := 0
  bits _ _ := 0
  time A I := ⌈familyCost C A I⌉₊
  cost A I := familyCost C A I
  admits _ I := Adm C I

/-- The masked cost is always nonnegative. If `Adm C I` holds, `familyCost C A I` is `ratio A I`, a ratio of nonnegative travelled and opt values; otherwise it is `0` by definition of `familyCost`. -/
theorem familyCost_nonneg (C : Instance → Prop) (A : Algorithm) (I : Instance) :
    0 ≤ familyCost C A I := by
  unfold familyCost
  split_ifs
  · exact div_nonneg (travelled_nonneg A I) (opt_nonneg I)
  · exact le_refl _

/-- On an admitted instance the mask disappears. If `h : Adm C I`, then for every algorithm `A`, `familyCost C A I = ratio A I`, since the `if` in the definition of `familyCost` takes the admitted branch. -/
theorem familyCost_of_adm {C : Instance → Prop} {I : Instance} (h : Adm C I) (A : Algorithm) :
    familyCost C A I = ratio A I := by
  simp [familyCost, h]

/-- Positive cost implies admission. If `0 < familyCost C A I` (`h`), then `Adm C I`: a non-admitted instance would have `familyCost C A I = 0` by the definition of `familyCost`, contradicting `h`. -/
theorem adm_of_familyCost_pos {C : Instance → Prop} {A : Algorithm} {I : Instance}
    (h : 0 < familyCost C A I) : Adm C I := by
  by_contra hn
  have h0 : familyCost C A I = 0 := by simp [familyCost, hn]
  rw [h0] at h
  exact lt_irrefl _ h

/-- **The strict ratio reading**: on an admitted instance, `cost ≤ ρ ↔ ALG ≤ ρ · OPT`. -/
theorem familyCost_le_iff {C : Instance → Prop} {I : Instance} (h : Adm C I) (A : Algorithm)
    (ρ : ℝ) : familyCost C A I ≤ ρ ↔ travelled A I ≤ ρ * opt I := by
  rw [familyCost_of_adm h]
  exact ratio_le_iff h.2 ρ

/-- The cost is monotone in the class. If every instance of `C'` is an instance of `C` (`hsub`), then for every algorithm `A` and instance `I`, `familyCost C' A I ≤ familyCost C A I`: when `I` is admitted for `C'` it is admitted for `C` and both costs equal `ratio A I`, and otherwise the left-hand cost is `0` and the right-hand cost is nonnegative by `familyCost_nonneg`. -/
theorem familyCost_mono {C' C : Instance → Prop} (hsub : ∀ I, C' I → C I) (A : Algorithm)
    (I : Instance) : familyCost C' A I ≤ familyCost C A I := by
  by_cases h : Adm C' I
  · rw [familyCost_of_adm h, familyCost_of_adm ⟨hsub I h.1, h.2⟩]
  · have h0 : familyCost C' A I = 0 := by simp [familyCost, h]
    rw [h0]
    exact familyCost_nonneg C A I

/-- **The witnesses of a lower bound are admitted**: for `r - ε > 0`, every witness of `RNeeds`
for an algorithm that solves the class is an admitted instance of the class. -/
theorem rneeds_witness_adm {A : Assumptions} {C : Instance → Prop} {r : ℝ}
    (h : RNeeds (familyModel A C) r) (alg : Algorithm)
    (hsol : ∀ I, Adm C I → Explores alg I) {ε : ℝ} (hε : 0 < ε) (hεr : ε < r) :
    ∃ I, Adm C I ∧ r - ε ≤ familyCost C alg I := by
  obtain ⟨I, hI⟩ := h alg hsol ε hε
  have hI' : r - ε ≤ familyCost C alg I := hI
  exact ⟨I, adm_of_familyCost_pos (by linarith), hI'⟩

/-- **Transfer to a larger class** (contract item 4): an algorithm that solves every instance of
`C` solves every instance of `C' ⊆ C`, and its cost on `C` dominates its cost on `C'`. -/
theorem RNeeds.mono_class {A A' : Assumptions} {C' C : Instance → Prop}
    (hsub : ∀ I, C' I → C I) {r : ℝ} (h : RNeeds (familyModel A C') r) :
    RNeeds (familyModel A' C) r := by
  intro alg hsol ε hε
  have hsol' : ∀ I : Instance, Adm C' I → Explores alg I :=
    fun I hI => hsol I ⟨hsub I hI.1, hI.2⟩
  obtain ⟨I, hI⟩ := h alg hsol' ε hε
  have hI' : r - ε ≤ familyCost C' alg I := hI
  exact ⟨I, le_trans hI' (familyCost_mono hsub alg I)⟩

/-! ## The classes and models of the variants -/

/-- Planar instances. -/
def planarClass (I : Instance) : Prop := Planar I.G

/-- Subcubic planar instances (the witness class of [Baligacs2026Lower] Thm 1). -/
def subcubicPlanarClass (I : Instance) : Prop := Subcubic I.G ∧ Planar I.G

/-- `H`-minor-free instances. -/
def minorFreeClass {W : Type} (H : SimpleGraph W) (I : Instance) : Prop := MinorFree H I.G

/-- All instances. -/
def generalClass (_ : Instance) : Prop := True

/-- **The model of `planar`**. -/
noncomputable def model_planar : Model :=
  familyModel Claims.online_exploration.assumptions_planar planarClass

/-- **The model of the subcubic planar instances** (witness class of R2). -/
noncomputable def model_subcubic_planar : Model :=
  familyModel Claims.online_exploration.assumptions_planar subcubicPlanarClass

/-- **The model of `minor-free`**, for a fixed excluded minor `H`. -/
noncomputable def model_minor_free {W : Type} (H : SimpleGraph W) : Model :=
  familyModel Claims.online_exploration.assumptions_minor_free (minorFreeClass H)

/-- **The model of `general`**. -/
noncomputable def model_general : Model :=
  familyModel Claims.online_exploration.assumptions_general generalClass

/-- The model carries the survey's assumptions of the variant `general`. -/
theorem model_general_assumptions :
    model_general.assumptions = Claims.online_exploration.assumptions_general := rfl

/-- **Contract item 2(a)**: subcubic planar instances are planar. -/
theorem subcubicPlanar_planar (I : Instance) (h : subcubicPlanarClass I) : planarClass I := h.2

/-- **Item 4, planar**: R2 on the subcubic planar class gives the bound on the planar class. -/
theorem rneeds_planar_of_subcubic {r : ℝ} (h : RNeeds model_subcubic_planar r) :
    RNeeds model_planar r :=
  RNeeds.mono_class (C' := subcubicPlanarClass) (C := planarClass) subcubicPlanar_planar h

/-- **Item 4, minor-free**: R2 gives the bound on the `H`-minor-free class for non-planar `H`. -/
theorem rneeds_minorFree_of_subcubic {W : Type} {H : SimpleGraph W} (hH : ¬ Planar H) {r : ℝ}
    (h : RNeeds model_subcubic_planar r) : RNeeds (model_minor_free H) r :=
  RNeeds.mono_class (C' := subcubicPlanarClass) (C := minorFreeClass H)
    (fun _ hI => Planar.minorFree_of_not_planar hH hI.2) h

/-- **Item 4, general**: R2 gives the bound on all instances. -/
theorem rneeds_general_of_subcubic {r : ℝ} (h : RNeeds model_subcubic_planar r) :
    RNeeds model_general r :=
  RNeeds.mono_class (C' := subcubicPlanarClass) (C := generalClass) (fun _ _ => trivial) h

/-! ## The best ratio (R4, form for the coordinator's 2b) -/

/-- **The best ratio** of a model: the least `ρ` with an algorithm of ratio at most `ρ`. -/
noncomputable def bestRatio (M : Model) : ℝ :=
  sInf {ρ : ℝ | RClaim M .finite .finite .finite (RBound.atMost ρ)}

/-- A lower bound does not exceed an upper bound for the same model. If `hN : RNeeds M r` and `hC : RClaim M a c b (RBound.atMost ρ)` for bounds `a`, `c`, `b`, then `r ≤ ρ`: otherwise `hN` applied to the algorithm supplied by `hC` and with `ε = (r - ρ) / 2` would give a witness whose cost exceeds `ρ`, contradicting `hC`. -/
theorem le_of_rneeds_rclaim {M : Model} {a c b : Bound M.World} {r ρ : ℝ} (hN : RNeeds M r)
    (hC : RClaim M a c b (RBound.atMost ρ)) : r ≤ ρ := by
  obtain ⟨alg, -, -, -, hcost, -, hsol⟩ := hC
  by_contra hlt'
  have hlt : ρ < r := not_le.1 hlt'
  obtain ⟨w, hw⟩ := hN alg hsol ((r - ρ) / 2) (by linarith)
  have hc : M.cost alg w ≤ ρ := hcost w
  linarith

/-- **R4 from the rows**: an upper row `ρ` and a lower row `r` bound the best ratio. -/
theorem bestRatio_bounds {M : Model} {r ρ : ℝ} (hN : RNeeds M r)
    (hC : RClaim M .finite .finite .finite (RBound.atMost ρ)) :
    r ≤ bestRatio M ∧ bestRatio M ≤ ρ := by
  constructor
  · exact le_csInf ⟨ρ, hC⟩ fun x hx => le_of_rneeds_rclaim hN hx
  · exact csInf_le ⟨r, fun x hx => le_of_rneeds_rclaim hN hx⟩ hC

/-- **`4 ≤ bestRatio model_planar ≤ 16`**, from R1 and R2 taken as hypotheses. -/
theorem bestRatio_planar_of_rows
    (h1 : RClaim model_planar .finite .finite .finite (RBound.atMost 16))
    (h2 : RNeeds model_subcubic_planar 4) :
    4 ≤ bestRatio model_planar ∧ bestRatio model_planar ≤ 16 :=
  bestRatio_bounds (rneeds_planar_of_subcubic h2) h1

/-! ## Non-vacuity: an admitted instance in each class -/

/-- The unit triangle of #727 (weights `1`, `OPT = 3`). -/
noncomputable abbrev tri : Instance := unitCycle (0 + 3) (by omega)

theorem tri_opt_pos : 0 < opt tri := (admitted_unitCycle 0).2

theorem tri_card : Fintype.card (Fin tri.n) = 3 := by
  show Fintype.card (Fin 3) = 3
  simp

theorem planar_tri : planarClass tri :=
  planar_of_card_le _ (by rw [tri_card]; omega)

theorem subcubicPlanar_tri : subcubicPlanarClass tri :=
  ⟨subcubic_of_card_le _ (by rw [tri_card]; omega), planar_tri⟩

theorem planar_nonvacuous (alg : Algorithm) : ∃ I, model_planar.admits alg I :=
  ⟨tri, planar_tri, tri_opt_pos⟩

theorem subcubicPlanar_nonvacuous (alg : Algorithm) : ∃ I, model_subcubic_planar.admits alg I :=
  ⟨tri, subcubicPlanar_tri, tri_opt_pos⟩

/-- Every `H` with at least four nodes leaves the triangle admitted (in particular `K5`, `K3,3`). -/
theorem minorFree_nonvacuous {W : Type} [Fintype W] (H : SimpleGraph W)
    (hW : 3 < Fintype.card W) (alg : Algorithm) : ∃ I, (model_minor_free H).admits alg I :=
  ⟨tri, minorFree_of_card_lt (by rw [tri_card]; exact hW), tri_opt_pos⟩

theorem general_nonvacuous (alg : Algorithm) : ∃ I, model_general.admits alg I :=
  ⟨tri, trivial, tri_opt_pos⟩

end MobilityMatters.Survey.OnlineExploration.Common
