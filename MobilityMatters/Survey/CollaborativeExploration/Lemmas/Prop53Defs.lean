module

public import MobilityMatters.Survey.CollaborativeExploration.Lemmas.LayeredTree

@[expose] public section

/-!
# [Cosson2025Asynchronous] Prop. 5.3: vocabulary of elementary updates

Hub task #2996 (Cos25 Prop. 5.3, piece of #1180), definitions shared by its pieces
`Prop53Core`, `Prop53Simulation`, `Prop53Length`, `Prop53Support`. Cos25 v2 §5.2 p.10 restricts to
elementary updates (one leaf deleted or forked); here a step deletes or forks a *set* of leaves at once
(one level). `ForksPositive` makes footnote 10 (no zero-mass leaf is expanded) an explicit hypothesis,
and `support` is the node set behind `L_z` (p.11).

| Lean | content | status |
|---|---|---|
| `ElemStep`, `Instance.Elementary`, `FracAlg.ValidElem`, `FracAlg.ForksPositive`, `FracAlg.support` | vocabulary | definition |
| `cfg_of_mem_layer` | the configuration at a leaf is its mass | PROVED |
-/

namespace MobilityMatters.Survey.CollaborativeExploration.LayeredTree

/-- One **elementary step** `L → L'` (Cos25 §5.2 p.10, in batches): a deletion of leaves (`L' ⊆ L`;
`L' = L` is a stay) or a one-level fork of a nonempty set `F ⊆ L` of leaves: the leaves outside `F`
stay, every leaf of `F` gets at least one child, and `L'` holds nothing else. -/
def ElemStep (L L' : Finset Node) : Prop :=
  L' ⊆ L ∨
    ∃ F ⊆ L, F.Nonempty ∧ L \ F ⊆ L' ∧ (∀ ℓ ∈ F, ∃ i : ℕ, ℓ ++ [i] ∈ L') ∧
      ∀ v ∈ L', v ∈ L \ F ∨ ∃ ℓ ∈ F, ∃ i : ℕ, v = ℓ ++ [i]

/-- An **elementary instance**: every step is an `ElemStep`. -/
def Instance.Elementary (I : Instance) : Prop :=
  ∀ t < I.len, ElemStep (I.layer t) (I.layer (t + 1))

/-- The algorithm outputs a distribution on the current layer of every elementary width-`w`
instance. -/
def FracAlg.ValidElem (z : FracAlg) (w : ℕ) : Prop :=
  ∀ I : Instance, I.Elementary → I.WidthLe w → ∀ t ≤ I.len, IsDist (I.layer t) (z.dist (I.hist t))

/-- The instance **forks only leaves of positive mass** for `z`: a leaf of `L t` that leaves the
layer while some descendant enters `L (t+1)` had positive `z`-mass at time `t` (Cos25 p.11 and
footnote 10, made explicit). -/
def FracAlg.ForksPositive (z : FracAlg) (I : Instance) : Prop :=
  ∀ t < I.len, ∀ ℓ ∈ I.layer t, ℓ ∉ I.layer (t + 1) → (∃ v ∈ I.layer (t + 1), ℓ <+: v) →
    0 < z.dist (I.hist t) ℓ

open Classical in
/-- The nodes `z` reaches with positive mass at some time (`L_z` of Cos25 p.11 is its card). -/
noncomputable def FracAlg.support (z : FracAlg) (I : Instance) : Finset Node :=
  I.nodes.filter fun u => ∃ t ≤ I.len, 0 < cfg (I.layer t) (z.dist (I.hist t)) u

/-- On a layer, the configuration at a leaf is the mass of the leaf. -/
theorem cfg_of_mem_layer {L : Finset Node} (hL : IsLayer L) (p : Node → ℝ) {ℓ : Node}
    (hℓ : ℓ ∈ L) : cfg L p ℓ = p ℓ := by
  unfold cfg
  rw [Finset.sum_eq_single_of_mem ℓ (Finset.mem_filter.2 ⟨hℓ, List.prefix_refl ℓ⟩)]
  intro v hv hne
  rcases Finset.mem_filter.1 hv with ⟨hvL, hpre⟩
  exact absurd (hL ℓ hℓ v hvL hpre).symm hne

end MobilityMatters.Survey.CollaborativeExploration.LayeredTree
