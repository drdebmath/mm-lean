module

public import MobilityMatters.Survey.CollaborativeExploration.Lemmas.Prop53Defs
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# [Cosson2025Asynchronous] Prop. 5.3: `δ`, `OT↑`, the potential and the argmin step

Hub task #3000 piece (Cos25 v2 §5.2 pp.10-13). Definitions shared by `Prop53Delta`,
`Prop53DeltaMono`, `Prop53Argmin`, `Prop53Prop5`, `Prop53StepDelete`, `Prop53StepFork` and
`Prop53Core`, and their basic facts. Configurations are `cfg L p` of distributions `p` on a layer
`L`; `IsDistOn L p` also asks `p = 0` off `L`, so a distribution is determined by its configuration.
`Pot Lz p L q` is the potential `D(δ(L), x, z) = Σ_u (z_u + δ_u - 2 x_u)_+` (Cos25 (6)) with `z` the
configuration of `p` on `Lz` and `x` that of `q` on `L`; `zstep` is the step (7) of the algorithm,
ties broken towards the largest `OT↑`.

| Lean | content | status |
|---|---|---|
| `cplus`, `delta`, `dsum`, `cfgSum`, `OTup`, `Pot`, `IsDistOn`, `Obj`, `IsArgmin`, `IsTieMin`, `zstep`, `rootDist`, `IsFork` | vocabulary | definition |
| `OTup_nonneg`, `OTup_self`, `OTup_triangle`, `Pot_nonneg` | basic facts | PROVED |
| `cfgSum_eq`, `OT_eq_OTup` | `Σ_u x_u = E[depth + 1]`; `OT = 2 OT↑ + Δ Σ_u x_u` | PROVED |
| `sum_diff_le_OT` | the mass of the deleted or forked leaves is at most `OT` | PROVED |
| `isDistOn_rootDist`, `cfgSum_rootDist`, `Pot_rootDist` | time 0 | PROVED |
-/

namespace MobilityMatters.Survey.CollaborativeExploration.LayeredTree

/-- `c⁺_u`: the number of children of `u` in the active subtree `T(L)`. -/
noncomputable def cplus (L : Finset Node) (u : Node) : ℕ :=
  ((active L).filter fun v => v.length = u.length + 1 ∧ u <+: v).card

/-- The **random-DFS configuration** `δ(L)` (Cos25 p.10): `δ_u = ∏_{k < |u|} 1 / c⁺_{u[:k]}` on
`T(L)` (the product over the strict ancestors of `u`), and `0` off `T(L)`. -/
noncomputable def delta (L : Finset Node) (u : Node) : ℝ :=
  if u ∈ active L then ∏ k ∈ Finset.range u.length, ((cplus L (u.take k) : ℝ))⁻¹ else 0

/-- `Σ_u δ_u(L)`. -/
noncomputable def dsum (L : Finset Node) : ℝ := ∑ u ∈ active L, delta L u

/-- `Σ_u x_u` for the configuration `x` of `p` on `L`. -/
noncomputable def cfgSum (L : Finset Node) (p : Node → ℝ) : ℝ := ∑ u ∈ active L, cfg L p u

/-- The mass moved up, `OT↑(x, x') = Σ_u (x_u - x'_u)_+` (Cos25 p.12). -/
noncomputable def OTup (L : Finset Node) (p : Node → ℝ) (L' : Finset Node) (p' : Node → ℝ) : ℝ :=
  ∑ u ∈ active L ∪ active L', max (cfg L p u - cfg L' p' u) 0

/-- The **potential** `D(δ(L), x, z) = Σ_u (z_u + δ_u(L) - 2 x_u)_+` (Cos25 (6)), `z` the configuration
of `p` on `Lz` and `x` the configuration of `q` on `L`. -/
noncomputable def Pot (Lz : Finset Node) (p : Node → ℝ) (L : Finset Node) (q : Node → ℝ) : ℝ :=
  ∑ u ∈ active Lz ∪ active L, max (cfg Lz p u + delta L u - 2 * cfg L q u) 0

/-- `p` is a distribution on `L` and vanishes off `L` (a point of `X(L)`). -/
def IsDistOn (L : Finset Node) (p : Node → ℝ) : Prop := IsDist L p ∧ ∀ v, v ∉ L → p v = 0

/-- The objective of (7): `OT↑(z(t-1), z) + D(δ(L), x, z)`, `z` a distribution on `Lz`. -/
noncomputable def Obj (L0 : Finset Node) (p0 : Node → ℝ) (Lz L : Finset Node) (q p : Node → ℝ) : ℝ :=
  OTup L0 p0 Lz p + Pot Lz p L q

/-- `p` minimises `Obj` over `X(Lz)`. -/
def IsArgmin (L0 : Finset Node) (p0 : Node → ℝ) (Lz L : Finset Node) (q p : Node → ℝ) : Prop :=
  IsDistOn Lz p ∧ ∀ p' : Node → ℝ, IsDistOn Lz p' → Obj L0 p0 Lz L q p ≤ Obj L0 p0 Lz L q p'

/-- `p` minimises `Obj` over `X(Lz)`, ties broken towards the largest `OT↑(z(t-1), ·)` (Cos25 (7)). -/
def IsTieMin (L0 : Finset Node) (p0 : Node → ℝ) (Lz L : Finset Node) (q p : Node → ℝ) : Prop :=
  IsArgmin L0 p0 Lz L q p ∧
    ∀ p' : Node → ℝ, IsArgmin L0 p0 Lz L q p' → OTup L0 p0 Lz p' ≤ OTup L0 p0 Lz p

/-- One step (7) of the algorithm `z`: from `z(t-1)` (`p0` on `L0`) and `x(t)` (`q` on `L`). -/
noncomputable def zstep (L0 : Finset Node) (p0 : Node → ℝ) (L : Finset Node) (q : Node → ℝ) :
    Node → ℝ :=
  Classical.epsilon (IsTieMin L0 p0 L L q)

/-- The distribution concentrated on the root. -/
noncomputable def rootDist : Node → ℝ := fun u => if u = [] then 1 else 0

/-- The fork clause of `ElemStep L L'` for the forked set `F`. -/
def IsFork (L L' F : Finset Node) : Prop :=
  F ⊆ L ∧ F.Nonempty ∧ L \ F ⊆ L' ∧ (∀ ℓ ∈ F, ∃ i : ℕ, ℓ ++ [i] ∈ L') ∧
    ∀ v ∈ L', v ∈ L \ F ∨ ∃ ℓ ∈ F, ∃ i : ℕ, v = ℓ ++ [i]

/-- Membership in the active subtree: being a prefix of a node of the layer. -/
theorem pot_mem_active {L : Finset Node} {u : Node} : u ∈ active L ↔ ∃ ℓ ∈ L, u <+: ℓ := by
  unfold active
  simp only [Finset.mem_biUnion, List.mem_toFinset, List.mem_inits]

/-- The active subtree of the root layer is the root alone. -/
theorem pot_active_root : active ({[]} : Finset Node) = {[]} := by
  ext u
  rw [pot_mem_active, Finset.mem_singleton]
  constructor
  · rintro ⟨ℓ, hℓ, hu⟩
    rw [Finset.mem_singleton] at hℓ
    subst hℓ
    exact List.prefix_nil.1 hu
  · rintro rfl
    exact ⟨[], Finset.mem_singleton_self _, List.prefix_refl _⟩

/-- `OT↑` may be summed over any superset of `T(L) ∪ T(L')`. -/
theorem pot_OTup_eq_sum_of_subset (L L' : Finset Node) (p p' : Node → ℝ) (S : Finset Node)
    (hS : active L ∪ active L' ⊆ S) :
    OTup L p L' p' = ∑ u ∈ S, max (cfg L p u - cfg L' p' u) 0 := by
  unfold OTup
  refine Finset.sum_subset hS ?_
  intro u _ hu
  rw [Finset.mem_union, not_or] at hu
  rw [cfg_eq_zero_of_not_mem_active L p u hu.1, cfg_eq_zero_of_not_mem_active L' p' u hu.2]
  simp

/-- The prefixes of a leaf `ℓ ∈ L` in `T(L)` are its `|ℓ| + 1` initial segments. -/
theorem pot_card_prefixes {L : Finset Node} {ℓ : Node} (hℓ : ℓ ∈ L) :
    ((active L).filter (fun u => u <+: ℓ)).card = ℓ.length + 1 := by
  have h : (active L).filter (fun u => u <+: ℓ) =
      (Finset.range (ℓ.length + 1)).image (fun k => ℓ.take k) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨-, hu⟩
      exact ⟨u.length, Nat.lt_succ_of_le hu.length_le, (List.prefix_iff_eq_take.1 hu).symm⟩
    · rintro ⟨k, -, rfl⟩
      have hk : ℓ.take k <+: ℓ := ⟨ℓ.drop k, List.take_append_drop k ℓ⟩
      exact ⟨pot_mem_active.2 ⟨ℓ, hℓ, hk⟩, hk⟩
  rw [h, Finset.card_image_of_injOn, Finset.card_range]
  intro a ha b hb hab
  simp only [Finset.coe_range, Set.mem_Iio] at ha hb
  have hl := congrArg List.length hab
  simp only [List.length_take] at hl
  omega

/-- `OT↑` is nonnegative: it is a sum of terms `max (x_u - x'_u) 0`, each at least `0`. -/
theorem OTup_nonneg (L : Finset Node) (p : Node → ℝ) (L' : Finset Node) (p' : Node → ℝ) :
    0 ≤ OTup L p L' p' := by
  exact Finset.sum_nonneg (fun _ _ => le_max_right _ _)

/-- A configuration moves no mass up to itself: `OT↑(x, x) = 0`, since every term is `max 0 0`. -/
theorem OTup_self (L : Finset Node) (p : Node → ℝ) : OTup L p L p = 0 := by
  simp [OTup]

/-- Triangle inequality for `OT↑`: `OT↑(x₁, x₃) ≤ OT↑(x₁, x₂) + OT↑(x₂, x₃)`. Termwise, `(a - c)_+ ≤ (a - b)_+ + (b - c)_+`, summed over a common superset of the three active subtrees. -/
theorem OTup_triangle (L₁ L₂ L₃ : Finset Node) (p₁ p₂ p₃ : Node → ℝ) :
    OTup L₁ p₁ L₃ p₃ ≤ OTup L₁ p₁ L₂ p₂ + OTup L₂ p₂ L₃ p₃ := by
  have h13 : active L₁ ∪ active L₃ ⊆ active L₁ ∪ active L₂ ∪ active L₃ := by
    intro u hu
    simp only [Finset.mem_union] at hu ⊢
    rcases hu with hu | hu
    · exact Or.inl (Or.inl hu)
    · exact Or.inr hu
  have h12 : active L₁ ∪ active L₂ ⊆ active L₁ ∪ active L₂ ∪ active L₃ :=
    Finset.subset_union_left
  have h23 : active L₂ ∪ active L₃ ⊆ active L₁ ∪ active L₂ ∪ active L₃ := by
    intro u hu
    simp only [Finset.mem_union] at hu ⊢
    rcases hu with hu | hu
    · exact Or.inl (Or.inr hu)
    · exact Or.inr hu
  rw [pot_OTup_eq_sum_of_subset _ _ _ _ _ h13, pot_OTup_eq_sum_of_subset _ _ _ _ _ h12,
    pot_OTup_eq_sum_of_subset _ _ _ _ _ h23, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun u _ => ?_)
  refine max_le ?_ (add_nonneg (le_max_right _ _) (le_max_right _ _))
  have h1 := le_max_left (cfg L₁ p₁ u - cfg L₂ p₂ u) 0
  have h2 := le_max_left (cfg L₂ p₂ u - cfg L₃ p₃ u) 0
  linarith

/-- The potential `D(δ(L), x, z)` is nonnegative, being a sum of positive parts `(·)_+`. -/
theorem Pot_nonneg (Lz : Finset Node) (p : Node → ℝ) (L : Finset Node) (q : Node → ℝ) :
    0 ≤ Pot Lz p L q := by
  exact Finset.sum_nonneg (fun _ _ => le_max_right _ _)

/-- `Σ_u x_u` is the expected depth plus one. -/
theorem cfgSum_eq (L : Finset Node) (p : Node → ℝ) :
    cfgSum L p = ∑ ℓ ∈ L, p ℓ * ((ℓ.length : ℝ) + 1) := by
  unfold cfgSum cfg
  have h : ∀ u ℓ, u ∈ active L ∧ ℓ ∈ L.filter (fun ℓ => u <+: ℓ) ↔
      u ∈ (active L).filter (fun u => u <+: ℓ) ∧ ℓ ∈ L := by
    intro u ℓ
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, h3⟩, h2⟩
    · rintro ⟨⟨h1, h3⟩, h2⟩
      exact ⟨h1, h2, h3⟩
  rw [Finset.sum_comm' h]
  refine Finset.sum_congr rfl (fun ℓ hℓ => ?_)
  rw [Finset.sum_const, nsmul_eq_mul, pot_card_prefixes hℓ]
  push_cast
  ring

/-- `OT(x, x') = 2 OT↑(x, x') + Σ_u x'_u - Σ_u x_u` (Cos25 p.12). -/
theorem OT_eq_OTup (L : Finset Node) (p : Node → ℝ) (L' : Finset Node) (p' : Node → ℝ) :
    OT L p L' p' = 2 * OTup L p L' p' + (cfgSum L' p' - cfgSum L p) := by
  have hsub : ∀ (L₀ : Finset Node) (p₀ : Node → ℝ), active L₀ ⊆ active L ∪ active L' →
      cfgSum L₀ p₀ = ∑ u ∈ active L ∪ active L', cfg L₀ p₀ u := by
    intro L₀ p₀ h
    unfold cfgSum
    exact Finset.sum_subset h (fun u _ hu => cfg_eq_zero_of_not_mem_active L₀ p₀ u hu)
  rw [hsub L p Finset.subset_union_left, hsub L' p' Finset.subset_union_right]
  unfold OT OTup
  rw [two_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rcases le_total (cfg L p u) (cfg L' p' u) with h | h
  · rw [abs_of_nonpos (sub_nonpos.2 h), max_eq_right (sub_nonpos.2 h)]
    ring
  · rw [abs_of_nonneg (sub_nonneg.2 h), max_eq_left (sub_nonneg.2 h)]
    ring

/-- For any two layers, the mass of the leaves of `L` that are not in `L'` is at most `OT`: a leaf
`ℓ ∈ L \ L'` either loses its mass at `ℓ` or passes it to descendants in `L'`, which lie outside
`T(L)`; the descendant sets are disjoint across `ℓ` (`L` is an antichain). -/
theorem pot_sum_diff_le_OT {L L' : Finset Node} (hL : IsLayer L) (hL' : IsLayer L')
    (q q' : Node → ℝ) : ∑ ℓ ∈ L \ L', q ℓ ≤ OT L q L' q' := by
  have F1 : ∀ ℓ ∈ L \ L', ∀ v ∈ L'.filter (fun v => ℓ <+: v),
      q' v ≤ |cfg L q v - cfg L' q' v| := by
    intro ℓ hℓ v hv
    rcases Finset.mem_sdiff.1 hℓ with ⟨hℓL, hℓL'⟩
    rcases Finset.mem_filter.1 hv with ⟨hvL', hlv⟩
    have hna : v ∉ active L := by
      intro hva
      rcases pot_mem_active.1 hva with ⟨m, hm, hvm⟩
      have hlm : ℓ = m := hL ℓ hℓL m hm (hlv.trans hvm)
      rw [← hlm] at hvm
      have hvl : v = ℓ := hvm.eq_of_length (le_antisymm hvm.length_le hlv.length_le)
      exact hℓL' (by rw [← hvl]; exact hvL')
    rw [cfg_eq_zero_of_not_mem_active L q v hna, cfg_of_mem_layer hL' q' hvL', zero_sub, abs_neg]
    exact le_abs_self _
  have F2 : ∀ ℓ ∈ L \ L', q ℓ ≤ |cfg L q ℓ - cfg L' q' ℓ| +
      ∑ v ∈ L'.filter (fun v => ℓ <+: v), |cfg L q v - cfg L' q' v| := by
    intro ℓ hℓ
    have hc : cfg L' q' ℓ = ∑ v ∈ L'.filter (fun v => ℓ <+: v), q' v := rfl
    calc q ℓ = (cfg L q ℓ - cfg L' q' ℓ) + cfg L' q' ℓ := by
          rw [cfg_of_mem_layer hL q (Finset.mem_sdiff.1 hℓ).1]
          ring
      _ ≤ _ := add_le_add (le_abs_self _) ((le_of_eq hc).trans (Finset.sum_le_sum (F1 ℓ hℓ)))
  have F3 : (↑(L \ L') : Set Node).PairwiseDisjoint (fun ℓ => L'.filter (fun v => ℓ <+: v)) := by
    intro ℓ₁ h₁ ℓ₂ h₂ hne
    refine Finset.disjoint_left.2 ?_
    intro v hv1 hv2
    have hv1' := (Finset.mem_filter.1 hv1).2
    have hv2' := (Finset.mem_filter.1 hv2).2
    have h₁L := (Finset.mem_sdiff.1 (Finset.mem_coe.1 h₁)).1
    have h₂L := (Finset.mem_sdiff.1 (Finset.mem_coe.1 h₂)).1
    rcases le_total ℓ₁.length ℓ₂.length with h | h
    · exact hne (hL _ h₁L _ h₂L (List.prefix_of_prefix_length_le hv1' hv2' h))
    · exact hne (hL _ h₂L _ h₁L (List.prefix_of_prefix_length_le hv2' hv1' h)).symm
  have F4 : Disjoint (L \ L') ((L \ L').biUnion (fun ℓ => L'.filter (fun v => ℓ <+: v))) := by
    rw [Finset.disjoint_left]
    intro u hu hu'
    rcases Finset.mem_biUnion.1 hu' with ⟨ℓ, -, hv⟩
    exact (Finset.mem_sdiff.1 hu).2 (Finset.mem_filter.1 hv).1
  have F5 : (L \ L') ∪ (L \ L').biUnion (fun ℓ => L'.filter (fun v => ℓ <+: v)) ⊆
      active L ∪ active L' := by
    intro u hu
    rcases Finset.mem_union.1 hu with hu | hu
    · exact Finset.mem_union_left _
        (pot_mem_active.2 ⟨u, (Finset.mem_sdiff.1 hu).1, List.prefix_refl u⟩)
    · rcases Finset.mem_biUnion.1 hu with ⟨ℓ, -, hv⟩
      exact Finset.mem_union_right _
        (pot_mem_active.2 ⟨u, (Finset.mem_filter.1 hv).1, List.prefix_refl u⟩)
  calc ∑ ℓ ∈ L \ L', q ℓ
      ≤ ∑ ℓ ∈ L \ L', (|cfg L q ℓ - cfg L' q' ℓ| +
          ∑ v ∈ L'.filter (fun v => ℓ <+: v), |cfg L q v - cfg L' q' v|) := Finset.sum_le_sum F2
    _ = ∑ u ∈ (L \ L') ∪ (L \ L').biUnion (fun ℓ => L'.filter (fun v => ℓ <+: v)),
          |cfg L q u - cfg L' q' u| := by
        rw [Finset.sum_union F4, Finset.sum_biUnion F3, Finset.sum_add_distrib]
    _ ≤ ∑ u ∈ active L ∪ active L', |cfg L q u - cfg L' q' u| :=
        Finset.sum_le_sum_of_subset_of_nonneg F5 (fun _ _ _ => abs_nonneg _)
    _ = OT L q L' q' := rfl

/-- The mass of the leaves that leave the layer in an elementary step is at most the transport cost. -/
theorem sum_diff_le_OT {L L' : Finset Node} (hL : IsLayer L) (hL' : IsLayer L')
    (hst : ElemStep L L') (q q' : Node → ℝ) (hq : IsDist L q) (hq' : IsDist L' q') :
    ∑ ℓ ∈ L \ L', q ℓ ≤ OT L q L' q' := by
  have _hst := hst
  have _hq := hq
  have _hq' := hq'
  exact pot_sum_diff_le_OT hL hL' q q'

/-- The root distribution is a distribution on the root layer `{[]}` and vanishes off it; it is the time-0 configuration of the algorithm. -/
theorem isDistOn_rootDist : IsDistOn {[]} rootDist := by
  refine ⟨⟨fun ℓ hℓ => ?_, ?_⟩, fun v hv => ?_⟩
  · rw [Finset.mem_singleton.1 hℓ]
    simp [rootDist]
  · simp [rootDist]
  · rw [Finset.mem_singleton] at hv
    simp [rootDist, hv]

theorem cfgSum_rootDist : cfgSum {[]} rootDist = 1 := by
  rw [cfgSum_eq]
  norm_num [rootDist]

/-- The potential vanishes at time 0. -/
theorem Pot_rootDist (q : Node → ℝ) (hq : IsDist {[]} q) : Pot {[]} rootDist {[]} q = 0 := by
  have hd : delta {[]} [] = 1 := by
    simp [delta, pot_active_root]
  unfold Pot
  rw [pot_active_root, Finset.union_self, Finset.sum_singleton, cfg_root, cfg_root, hq.2, hd]
  norm_num [rootDist]

end MobilityMatters.Survey.CollaborativeExploration.LayeredTree
