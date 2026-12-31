module

public import MobilityMatters.Survey.CollaborativeExploration.Lemmas.Prop53Pot
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Algebra.Ring.Real

@[expose] public section

/-!
# [Cosson2025Asynchronous] Prop. 5.3: the tie-broken argmin of (7) exists

Hub task #3000 piece (Cos25 v2 §5.2 p.11). `Obj` is continuous on the compact simplex `X(Lz)` of the
finite layer `Lz` (finite sums of `max` of affine maps of the masses), so its minimisers form a
nonempty compact set, on which the continuous `OT↑(z(t-1), ·)` attains its maximum.

| Lean | content | status |
|---|---|---|
| `tieMin_exists` | a tie-broken minimiser of (7) exists on every nonempty layer | PROVED |
| `am_isCompact`, `am_cont_cfg`, `am_cont_OTup`, `am_cont_Obj` | `X(Lz)` is compact in `Node → ℝ`; `cfg`, `OT↑`, `Obj` are continuous in the masses | PROVED |
-/

namespace MobilityMatters.Survey.CollaborativeExploration.LayeredTree

/-- `X(Lz)`, the distributions on `Lz` that vanish off `Lz`, is compact in the product topology:
a closed subset of `∏_v [0, 1]`. -/
theorem am_isCompact (Lz : Finset Node) : IsCompact {p : Node → ℝ | IsDistOn Lz p} := by
  have hA : IsClosed {p : Node → ℝ | ∀ ℓ ∈ Lz, 0 ≤ p ℓ} := by
    have h : {p : Node → ℝ | ∀ ℓ ∈ Lz, 0 ≤ p ℓ} = ⋂ ℓ, ⋂ (_ : ℓ ∈ Lz), {p | 0 ≤ p ℓ} := by
      ext p
      simp
    rw [h]
    exact isClosed_iInter fun ℓ => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_apply ℓ)
  have hB : IsClosed {p : Node → ℝ | ∑ ℓ ∈ Lz, p ℓ = 1} :=
    isClosed_eq (continuous_finsetSum _ fun ℓ _ => continuous_apply ℓ) continuous_const
  have hC : IsClosed {p : Node → ℝ | ∀ v, v ∉ Lz → p v = 0} := by
    have h : {p : Node → ℝ | ∀ v, v ∉ Lz → p v = 0} = ⋂ v, ⋂ (_ : v ∉ Lz), {p | p v = 0} := by
      ext p
      simp
    rw [h]
    exact isClosed_iInter fun v => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply v) continuous_const
  have hS : {p : Node → ℝ | IsDistOn Lz p} =
      {p : Node → ℝ | ∀ ℓ ∈ Lz, 0 ≤ p ℓ} ∩ {p | ∑ ℓ ∈ Lz, p ℓ = 1} ∩
        {p | ∀ v, v ∉ Lz → p v = 0} := Set.ext fun _ => Iff.rfl
  have hsub : {p : Node → ℝ | IsDistOn Lz p} ⊆
      Set.univ.pi (fun _ : Node => Set.Icc (0 : ℝ) 1) := by
    intro p hp
    have hp' : IsDistOn Lz p := hp
    refine Set.mem_univ_pi.2 fun v => ?_
    by_cases hv : v ∈ Lz
    · exact ⟨hp'.1.1 v hv,
        (Finset.single_le_sum (f := p) (fun ℓ hℓ => hp'.1.1 ℓ hℓ) hv).trans (le_of_eq hp'.1.2)⟩
    · rw [hp'.2 v hv]
      exact ⟨le_refl 0, zero_le_one⟩
  rw [hS] at hsub ⊢
  exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset
    ((hA.inter hB).inter hC) hsub

/-- The configuration at a node is a finite sum of masses: continuous in the masses. -/
theorem am_cont_cfg (Lz : Finset Node) (u : Node) :
    Continuous fun p : Node → ℝ => cfg Lz p u := by
  unfold cfg
  exact continuous_finsetSum _ fun ℓ _ => continuous_apply ℓ

/-- `OT↑(z(t-1), ·)` is continuous in the masses. -/
theorem am_cont_OTup (L0 : Finset Node) (p0 : Node → ℝ) (Lz : Finset Node) :
    Continuous fun p : Node → ℝ => OTup L0 p0 Lz p := by
  unfold OTup
  exact continuous_finsetSum _ fun u _ =>
    (continuous_const.sub (am_cont_cfg Lz u)).max continuous_const

/-- The objective of (7) is continuous in the masses. -/
theorem am_cont_Obj (L0 : Finset Node) (p0 : Node → ℝ) (Lz L : Finset Node) (q : Node → ℝ) :
    Continuous fun p : Node → ℝ => Obj L0 p0 Lz L q p := by
  unfold Obj Pot
  exact (am_cont_OTup L0 p0 Lz).add (continuous_finsetSum _ fun u _ =>
    (((am_cont_cfg Lz u).add continuous_const).sub continuous_const).max continuous_const)

/-- Existence of a tie-broken minimiser of the objective (7). For every nonempty layer `Lz`, every `L0`, `p0`, `L` and `q`, there is a distribution `p` with `IsTieMin L0 p0 Lz L q p`: `p` minimises `Obj` over the simplex `X(Lz)`, and among all minimisers it maximises `OTup L0 p0 Lz`. Proof: `Obj` is continuous on the compact simplex (`am_isCompact`, `am_cont_Obj`), so the minimisers form a nonempty compact set, on which the continuous `OTup` attains its maximum (`am_cont_OTup`). -/
theorem tieMin_exists (L0 : Finset Node) (p0 : Node → ℝ) {Lz : Finset Node} (hne : Lz.Nonempty)
    (L : Finset Node) (q : Node → ℝ) : ∃ p, IsTieMin L0 p0 Lz L q p := by
  have hK := am_isCompact Lz
  obtain ⟨ℓ0, hℓ0⟩ := hne
  have hnS : ({p : Node → ℝ | IsDistOn Lz p}).Nonempty := by
    refine ⟨fun v => if v = ℓ0 then 1 else 0, ?_⟩
    show IsDistOn Lz (fun v => if v = ℓ0 then (1 : ℝ) else 0)
    refine ⟨⟨fun ℓ _ => ?_, ?_⟩, fun v hv => ?_⟩
    · show (0 : ℝ) ≤ if ℓ = ℓ0 then 1 else 0
      split_ifs <;> norm_num
    · simp [hℓ0]
    · have hne' : v ≠ ℓ0 := fun h => hv (by rw [h]; exact hℓ0)
      simp [hne']
  obtain ⟨p1, hp1S, hp1min⟩ := hK.exists_isMinOn hnS (am_cont_Obj L0 p0 Lz L q).continuousOn
  have hmin : ∀ p', IsDistOn Lz p' → Obj L0 p0 Lz L q p1 ≤ Obj L0 p0 Lz L q p' :=
    fun p' hp' => isMinOn_iff.1 hp1min p' hp'
  have hMc : IsCompact ({p : Node → ℝ | IsDistOn Lz p} ∩
      {p | Obj L0 p0 Lz L q p = Obj L0 p0 Lz L q p1}) :=
    hK.inter_right (isClosed_eq (am_cont_Obj L0 p0 Lz L q) continuous_const)
  have hMn : ({p : Node → ℝ | IsDistOn Lz p} ∩
      {p | Obj L0 p0 Lz L q p = Obj L0 p0 Lz L q p1}).Nonempty :=
    ⟨p1, hp1S, show Obj L0 p0 Lz L q p1 = Obj L0 p0 Lz L q p1 from rfl⟩
  obtain ⟨p2, ⟨hp2S, hp2eq⟩, hp2max⟩ :=
    hMc.exists_isMaxOn hMn (am_cont_OTup L0 p0 Lz).continuousOn
  have hp2eq' : Obj L0 p0 Lz L q p2 = Obj L0 p0 Lz L q p1 := hp2eq
  refine ⟨p2, ⟨hp2S, fun p' hp' => ?_⟩, fun p' hp' => ?_⟩
  · rw [hp2eq']
    exact hmin p' hp'
  · have heq : Obj L0 p0 Lz L q p' = Obj L0 p0 Lz L q p1 :=
      le_antisymm (hp'.2 p1 hp1S) (hmin p' hp'.1)
    exact isMaxOn_iff.1 hp2max p' ⟨hp'.1, heq⟩

end MobilityMatters.Survey.CollaborativeExploration.LayeredTree
