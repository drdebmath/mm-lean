module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Lattice.Fold

@[expose] public section

/-!
# Layered (fractional) tree traversal: the vocabulary of [Cosson2025Asynchronous] §2.1-2.2 and §5.1

Hub task #1180, piece P1 (contract approved 7 Dec 2026). Nodes are lists of ports from the root
(Cos25 v2 §2.1, p.3); `u` is an ancestor of `v` (`u ⪰ v`) when `u` is a prefix of `v`. A layer is an
antichain; a width-`w` layered instance is a finite monotone sequence of nonempty layers
`L 0 = {r} ⪰ L 1 ⪰ ... ⪰ L len` of at most `w` nodes each (Cos25 §2.2 p.4, with the root layer
`L 0 = {r}` prepended: this only adds the first move out of the root). A fractional algorithm maps
the history `L(≤ t)` to a probability distribution on `L t` (p.5); configurations
`x_u = Σ_{ℓ ∈ L, u ⪰ ℓ} p_ℓ` and the transport cost `OT(x, x') = Σ_u |x_u - x'_u|` (p.4).
Def. 5.1 (p.9): `(a, b)` overhead, `Cost ≤ a · L + b · D`, here on width-`w` instances.

| Lean | content | status |
|---|---|---|
| `Node`, `IsLayer`, `LayerGe`, `active` | nodes, layers, `L ⪰ L'`, `T(L)` | definition |
| `Instance`, `WidthLe`, `depth`, `nodes`, `length`, `hist` | layered instances | definition |
| `cfg`, `IsDist`, `OT` | configurations on a layer, transport cost | definition |
| `FracAlg`, `ValidW`, `Cost`, `HasOverhead`, `Competitive` | fractional algorithms | definition |
| `BCR23.FractionalTraversalLower` | Cos25 Thm 2.2 (p.5), from BCR23 Sec. 3.6 | definition; proved in `TraversalLower.lean` |
| `cfg_root`, `cfg_nonneg`, `cfg_le_cfg_of_prefix`, `OT_nonneg`, `OT_comm`, `OT_triangle`, `OT_le_of_cfg_diff` | basic facts | PROVED |
-/

namespace MobilityMatters.Survey.CollaborativeExploration.LayeredTree

/-- A **node**: the list of ports leading from the root `[]` to it (Cos25 §2.1). -/
abbrev Node := List ℕ

/-- A **layer**: an antichain for the ancestor order (`u ⪰ v` iff `u <+: v`). -/
def IsLayer (L : Finset Node) : Prop := ∀ u ∈ L, ∀ v ∈ L, u <+: v → u = v

/-- `L ⪰ L'`: every node of `L'` has an ancestor in `L`. -/
def LayerGe (L L' : Finset Node) : Prop := ∀ v ∈ L', ∃ u ∈ L, u <+: v

/-- The **active subtree** `T(L)`: the nodes with a descendant in `L` (all prefixes of nodes of `L`). -/
def active (L : Finset Node) : Finset Node := L.biUnion fun ℓ => ℓ.inits.toFinset

/-- A **layered tree instance**: layers `0, …, len`, the first one the root alone, each a nonempty
antichain, each `⪰` the next. -/
structure Instance where
  len : ℕ
  layer : ℕ → Finset Node
  layer_zero : layer 0 = {[]}
  isLayer : ∀ t ≤ len, IsLayer (layer t)
  nonempty : ∀ t ≤ len, (layer t).Nonempty
  mono : ∀ t < len, LayerGe (layer t) (layer (t + 1))

/-- The instance has **width** at most `w`. -/
def Instance.WidthLe (I : Instance) (w : ℕ) : Prop := ∀ t ≤ I.len, (I.layer t).card ≤ w

/-- The **depth** `D`: the maximum depth of a node of a layer. -/
def Instance.depth (I : Instance) : ℕ :=
  (Finset.range (I.len + 1)).sup fun t => (I.layer t).sup List.length

/-- The nodes of the underlying tree `⋃_t T(L t)`. -/
def Instance.nodes (I : Instance) : Finset Node :=
  (Finset.range (I.len + 1)).biUnion fun t => active (I.layer t)

/-- The **length** `L`: the number of nodes of the underlying tree. -/
def Instance.length (I : Instance) : ℕ := I.nodes.card

/-- The **history** `L(≤ t) = [L 0, …, L t]`. -/
def Instance.hist (I : Instance) (t : ℕ) : List (Finset Node) := (List.range (t + 1)).map I.layer

/-- The **configuration** of the distribution `p` on the layer `L`: `x_u = Σ_{ℓ ∈ L, u ⪰ ℓ} p ℓ`. -/
noncomputable def cfg (L : Finset Node) (p : Node → ℝ) (u : Node) : ℝ :=
  ∑ ℓ ∈ L.filter (fun ℓ => u <+: ℓ), p ℓ

/-- `p` is a **probability distribution** on `L`. -/
def IsDist (L : Finset Node) (p : Node → ℝ) : Prop := (∀ ℓ ∈ L, 0 ≤ p ℓ) ∧ ∑ ℓ ∈ L, p ℓ = 1

/-- The **transport cost** `OT(x, x') = Σ_u |x_u - x'_u|` between the configurations of `p` on `L`
and `p'` on `L'` (the terms outside `T(L) ∪ T(L')` vanish). -/
noncomputable def OT (L : Finset Node) (p : Node → ℝ) (L' : Finset Node) (p' : Node → ℝ) : ℝ :=
  ∑ u ∈ active L ∪ active L', |cfg L p u - cfg L' p' u|

/-- A **fractional algorithm**: a distribution for every history (Cos25 p.5). -/
structure FracAlg where
  dist : List (Finset Node) → Node → ℝ

/-- The algorithm outputs a distribution on the current layer of every width-`w` instance. -/
def FracAlg.ValidW (x : FracAlg) (w : ℕ) : Prop :=
  ∀ I : Instance, I.WidthLe w → ∀ t ≤ I.len, IsDist (I.layer t) (x.dist (I.hist t))

/-- The **cost** `Σ_t OT(x(t), x(t+1))` of the algorithm on the instance. -/
noncomputable def FracAlg.Cost (x : FracAlg) (I : Instance) : ℝ :=
  ∑ t ∈ Finset.range I.len,
    OT (I.layer t) (x.dist (I.hist t)) (I.layer (t + 1)) (x.dist (I.hist (t + 1)))

/-- **`(a, b)` overhead** on width-`w` instances (Cos25 Def. 5.1): `Cost ≤ a · L + b · D`. -/
def FracAlg.HasOverhead (x : FracAlg) (w : ℕ) (a b : ℝ) : Prop :=
  x.ValidW w ∧ ∀ I : Instance, I.WidthLe w → x.Cost I ≤ a * I.length + b * I.depth

/-- **`c`-competitive** for width-`w` tree traversal (Cos25 p.5): `Cost ≤ c · D`. -/
def FracAlg.Competitive (x : FracAlg) (w : ℕ) (c : ℝ) : Prop :=
  x.ValidW w ∧ ∀ I : Instance, I.WidthLe w → x.Cost I ≤ c * I.depth

/-- **Cos25 Theorem 2.2** (p.5), from BCR23 (Bubeck, Coester, Rabani, arXiv 2211.05753) Sec. 3.6: the
competitive ratio of width-`w` fractional tree traversal is `Ω(w²)`: one constant `cst > 0` such that
every fractional algorithm valid on width-`w` instances pays at least `cst · w² · D` on some width-`w`
instance of depth `D ≥ 1`. This is the statement only; the proof is `fractionalTraversalLower` in
`Lemmas/TraversalLower.lean` (hub task #7528). -/
def BCR23.FractionalTraversalLower : Prop :=
  ∃ cst : ℝ, 0 < cst ∧ ∀ w : ℕ, 1 ≤ w → ∀ x : FracAlg, x.ValidW w →
    ∃ I : Instance, I.WidthLe w ∧ 1 ≤ I.depth ∧ cst * (w : ℝ) ^ 2 * I.depth ≤ x.Cost I

/-- The configuration at the root `[]` is the total mass of `p` on `L`, since every node has the root as an ancestor. -/
theorem cfg_root (L : Finset Node) (p : Node → ℝ) : cfg L p [] = ∑ ℓ ∈ L, p ℓ := by
  unfold cfg
  rw [Finset.filter_true_of_mem (fun ℓ _ => List.nil_prefix)]

/-- The configuration of a probability distribution on a layer is nonnegative at every node, being a sum of nonnegative masses. -/
theorem cfg_nonneg (L : Finset Node) (p : Node → ℝ) (hp : IsDist L p) (u : Node) :
    0 ≤ cfg L p u :=
  Finset.sum_nonneg fun ℓ hℓ => hp.1 ℓ (Finset.mem_filter.1 hℓ).1

/-- `x_u ≥ Σ_{children v} x_v`, in the form: the configuration decreases along the ancestor order. -/
theorem cfg_le_cfg_of_prefix (L : Finset Node) (p : Node → ℝ) (hp : IsDist L p) (u v : Node)
    (h : u <+: v) : cfg L p v ≤ cfg L p u := by
  unfold cfg
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro ℓ hℓ
    rw [Finset.mem_filter] at hℓ ⊢
    exact ⟨hℓ.1, h.trans hℓ.2⟩
  · intro ℓ hℓ _
    exact hp.1 ℓ (Finset.mem_filter.1 hℓ).1

/-- The transport cost `OT` between two configurations is nonnegative, being a sum of absolute values. -/
theorem OT_nonneg (L : Finset Node) (p : Node → ℝ) (L' : Finset Node) (p' : Node → ℝ) :
    0 ≤ OT L p L' p' :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- The transport cost `OT` is symmetric: exchanging the two layers and distributions does not change it. -/
theorem OT_comm (L : Finset Node) (p : Node → ℝ) (L' : Finset Node) (p' : Node → ℝ) :
    OT L p L' p' = OT L' p' L p := by
  unfold OT
  rw [Finset.union_comm]
  exact Finset.sum_congr rfl fun u _ => abs_sub_comm _ _

/-- Outside the active subtree `T(L)` the configuration vanishes. -/
theorem cfg_eq_zero_of_not_mem_active (L : Finset Node) (p : Node → ℝ) (u : Node)
    (hu : u ∉ active L) : cfg L p u = 0 := by
  unfold cfg
  refine Finset.sum_eq_zero fun ℓ hℓ => ?_
  rw [Finset.mem_filter] at hℓ
  exact absurd (by
    unfold active
    rw [Finset.mem_biUnion]
    exact ⟨ℓ, hℓ.1, by rw [List.mem_toFinset, List.mem_inits]; exact hℓ.2⟩) hu

/-- The transport cost may be summed over any superset of `T(L) ∪ T(L')`. -/
theorem OT_eq_sum_of_subset (L L' : Finset Node) (p p' : Node → ℝ) (S : Finset Node)
    (hS : active L ∪ active L' ⊆ S) :
    OT L p L' p' = ∑ u ∈ S, |cfg L p u - cfg L' p' u| := by
  unfold OT
  refine Finset.sum_subset hS fun u _ hu => ?_
  rw [Finset.mem_union, not_or] at hu
  rw [cfg_eq_zero_of_not_mem_active L p u hu.1, cfg_eq_zero_of_not_mem_active L' p' u hu.2,
    sub_self, abs_zero]

/-- The transport cost `OT` satisfies the triangle inequality, by summing the pointwise bound over a common superset of the three active subtrees; it makes `OT` a pseudo-metric on configurations. -/
theorem OT_triangle (L₁ L₂ L₃ : Finset Node) (p₁ p₂ p₃ : Node → ℝ) :
    OT L₁ p₁ L₃ p₃ ≤ OT L₁ p₁ L₂ p₂ + OT L₂ p₂ L₃ p₃ := by
  set U := active L₁ ∪ active L₂ ∪ active L₃
  rw [OT_eq_sum_of_subset L₁ L₃ p₁ p₃ U (by intro u; simp only [U, Finset.mem_union]; tauto),
    OT_eq_sum_of_subset L₁ L₂ p₁ p₂ U (by intro u; simp only [U, Finset.mem_union]; tauto),
    OT_eq_sum_of_subset L₂ L₃ p₂ p₃ U (by intro u; simp only [U, Finset.mem_union]; tauto),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun u _ => abs_sub_le _ _ _

/-- The transport cost is at most the sum of the differences over any set `S` outside which the
two configurations agree (used to charge one robot move, `1/k` on one node, in Lemma 5.2). -/
theorem OT_le_of_cfg_diff (L L' : Finset Node) (p p' : Node → ℝ) (S : Finset Node)
    (hS : ∀ u ∈ active L ∪ active L', u ∉ S → cfg L p u = cfg L' p' u) :
    OT L p L' p' ≤ ∑ u ∈ S, |cfg L p u - cfg L' p' u| := by
  rw [OT_eq_sum_of_subset L L' p p' (active L ∪ active L' ∪ S) Finset.subset_union_left]
  refine le_of_eq (Finset.sum_subset Finset.subset_union_right ?_).symm
  intro u hu huS
  have hA : u ∈ active L ∪ active L' := by
    rcases Finset.mem_union.1 hu with h | h
    · exact h
    · exact absurd h huS
  rw [hS u hA huS, sub_self, abs_zero]

end MobilityMatters.Survey.CollaborativeExploration.LayeredTree
