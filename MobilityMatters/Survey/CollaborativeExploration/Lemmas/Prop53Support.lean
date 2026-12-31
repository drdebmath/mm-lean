module

public import MobilityMatters.Survey.CollaborativeExploration.Lemmas.Prop53Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# [Cosson2025Asynchronous] Prop. 5.3: `2^(-w) (L_z - 1) ≤ Cost x`, and depth `0`

Hub task #2996 piece. Cos25 v2 p.11: every node `u ≠ r` that `z` reaches has `x_u ≥ 2^(-w)` at that time
and `x_u = 0` at time `0` (`L 0 = {r}`), so `x` pays at least `2^(-w)` on it. The root is not charged,
which is why the count is `L_z - 1`. At depth `0` every layer is `{r}` and every cost vanishes.

| Lean | content | status |
|---|---|---|
| `support_le_cost` | `2^(-w) (|support z| - 1) ≤ Cost x` | PROVED |
| `cost_eq_zero_of_depth_eq_zero` | depth `0` gives cost `0` | PROVED |
-/

namespace MobilityMatters.Survey.CollaborativeExploration.LayeredTree

/-- Prop. 5.3 support bound. Let `x` be a fractional algorithm valid for width `w` and `z` another fractional algorithm, on an instance `J` of width at most `w`. Assume `h5`: whenever `z` puts positive mass on a node `ℓ` of layer `t`, `x` puts mass at least `2^(-w)` on `ℓ` at that time. Then `2^(-w) * (|support z| - 1) ≤ Cost x`. Every non-root node in the support of `z` forces `x` to move at least `2^(-w)` of mass onto it (it holds none at time `0`), and each transport step pays at least these differences. The root is not charged, hence the `- 1`. -/
theorem support_le_cost (w : ℕ) (x z : FracAlg) (hx : x.ValidW w) (J : Instance)
    (hJ : J.WidthLe w)
    (h5 : ∀ t ≤ J.len, ∀ ℓ ∈ J.layer t, 0 < z.dist (J.hist t) ℓ →
      1 / (2 : ℝ) ^ w ≤ x.dist (J.hist t) ℓ) :
    1 / (2 : ℝ) ^ w * ((z.support J).card - 1) ≤ x.Cost J := by
  classical
  set S' := (z.support J).erase [] with hS'
  have hdist := hx J hJ
  -- every non-root node reached by `z` costs `x` at least `2^(-w)`
  have key : ∀ u ∈ S', 1 / (2 : ℝ) ^ w ≤ ∑ s ∈ Finset.range J.len,
      |cfg (J.layer s) (x.dist (J.hist s)) u - cfg (J.layer (s + 1)) (x.dist (J.hist (s + 1))) u| := by
    intro u hu
    rcases Finset.mem_erase.1 hu with ⟨hune, hu⟩
    unfold FracAlg.support at hu
    rcases (Finset.mem_filter.1 hu).2 with ⟨t, ht, hpos⟩
    unfold cfg at hpos
    obtain ⟨ℓ, hℓ, hℓpos⟩ : ∃ ℓ ∈ (J.layer t).filter (fun ℓ => u <+: ℓ),
        0 < z.dist (J.hist t) ℓ := by
      by_contra hne
      push Not at hne
      exact absurd (Finset.sum_nonpos hne) (not_le.2 hpos)
    have hℓL := (Finset.mem_filter.1 hℓ).1
    have hx5 := h5 t ht ℓ hℓL hℓpos
    let f : ℕ → ℝ := fun s => cfg (J.layer s) (x.dist (J.hist s)) u
    have hft : 1 / (2 : ℝ) ^ w ≤ f t := by
      have : x.dist (J.hist t) ℓ ≤ f t := by
        show _ ≤ ∑ v ∈ (J.layer t).filter (fun v => u <+: v), x.dist (J.hist t) v
        exact Finset.single_le_sum (fun v hv => (hdist t ht).1 v (Finset.mem_filter.1 hv).1) hℓ
      linarith
    have hf0 : f 0 = 0 := by
      show cfg (J.layer 0) _ u = 0
      rw [J.layer_zero]
      unfold cfg
      refine Finset.sum_eq_zero fun v hv => ?_
      rcases Finset.mem_filter.1 hv with ⟨hv1, hv2⟩
      rw [Finset.mem_singleton] at hv1
      subst hv1
      exact absurd (List.prefix_nil.1 hv2) hune
    have htel : f t - f 0 ≤ ∑ s ∈ Finset.range t, |f s - f (s + 1)| := by
      rw [← Finset.sum_range_sub f t]
      refine Finset.sum_le_sum fun s _ => ?_
      rw [abs_sub_comm]
      exact le_abs_self _
    have hsub : ∑ s ∈ Finset.range t, |f s - f (s + 1)| ≤
        ∑ s ∈ Finset.range J.len, |f s - f (s + 1)| :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono ht) (fun _ _ _ => abs_nonneg _)
    show _ ≤ ∑ s ∈ Finset.range J.len, |f s - f (s + 1)|
    linarith
  -- each transport step pays at least the differences on `S'`
  have hOT : ∀ s ∈ Finset.range J.len,
      ∑ u ∈ S', |cfg (J.layer s) (x.dist (J.hist s)) u -
          cfg (J.layer (s + 1)) (x.dist (J.hist (s + 1))) u|
        ≤ OT (J.layer s) (x.dist (J.hist s)) (J.layer (s + 1)) (x.dist (J.hist (s + 1))) := by
    intro s _
    rw [OT_eq_sum_of_subset _ _ _ _ (active (J.layer s) ∪ active (J.layer (s + 1)) ∪ S')
      Finset.subset_union_left]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
      (fun _ _ _ => abs_nonneg _)
  have hcard : (z.support J).card ≤ S'.card + 1 := by
    have := Finset.pred_card_le_card_erase (s := z.support J) (a := []); rw [← hS'] at this
    omega
  have hcardR : ((z.support J).card : ℝ) - 1 ≤ S'.card := by
    have : ((z.support J).card : ℝ) ≤ S'.card + 1 := by exact_mod_cast hcard
    linarith
  have hw : (0 : ℝ) ≤ 1 / 2 ^ w := by positivity
  calc 1 / (2 : ℝ) ^ w * ((z.support J).card - 1) ≤ 1 / (2 : ℝ) ^ w * S'.card :=
        mul_le_mul_of_nonneg_left hcardR hw
    _ = ∑ _u ∈ S', 1 / (2 : ℝ) ^ w := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ u ∈ S', ∑ s ∈ Finset.range J.len,
          |cfg (J.layer s) (x.dist (J.hist s)) u -
            cfg (J.layer (s + 1)) (x.dist (J.hist (s + 1))) u| := Finset.sum_le_sum key
    _ = ∑ s ∈ Finset.range J.len, ∑ u ∈ S',
          |cfg (J.layer s) (x.dist (J.hist s)) u -
            cfg (J.layer (s + 1)) (x.dist (J.hist (s + 1))) u| := Finset.sum_comm
    _ ≤ x.Cost J := Finset.sum_le_sum hOT

/-- At depth `0` every layer of the instance `I` is `{[]}` (only the root), so any fractional algorithm `y` valid for width `w` (with `I` of width at most `w`) has cost `0`: consecutive configurations are both the unit mass at the root, so each transport step costs nothing. -/
theorem cost_eq_zero_of_depth_eq_zero (w : ℕ) (y : FracAlg) (hy : y.ValidW w) (I : Instance)
    (hI : I.WidthLe w) (hd : I.depth = 0) : y.Cost I = 0 := by
  classical
  have hlay : ∀ t ≤ I.len, I.layer t = {[]} := by
    intro t ht
    obtain ⟨a, ha⟩ := I.nonempty t ht
    have hnil : ∀ v ∈ I.layer t, v = [] := by
      intro v hv
      have h1 : v.length ≤ (I.layer t).sup List.length := Finset.le_sup (f := List.length) hv
      have h2 : (I.layer t).sup List.length ≤ I.depth :=
        Finset.le_sup (f := fun t => (I.layer t).sup List.length)
          (Finset.mem_range.2 (Nat.lt_succ_of_le ht))
      exact List.eq_nil_of_length_eq_zero (by omega)
    exact Finset.eq_singleton_iff_unique_mem.2 ⟨hnil a ha ▸ ha, hnil⟩
  have hc : ∀ p : Node → ℝ, IsDist {[]} p → ∀ u, cfg {[]} p u = if u = [] then 1 else 0 := by
    intro p hp u
    have h1 : p [] = 1 := by simpa using hp.2
    unfold cfg
    rw [Finset.filter_singleton]
    by_cases hu : u = []
    · subst hu
      simp [h1]
    · have : ¬ u <+: [] := fun h => hu (List.prefix_nil.1 h)
      simp [this, hu]
  unfold FracAlg.Cost
  refine Finset.sum_eq_zero fun s hs => ?_
  have hs' := Finset.mem_range.1 hs
  have h1 := hy I hI s hs'.le
  have h2 := hy I hI (s + 1) hs'
  rw [hlay s hs'.le] at h1 ⊢
  rw [hlay (s + 1) hs'] at h2 ⊢
  unfold OT
  refine Finset.sum_eq_zero fun u _ => ?_
  rw [hc _ h1, hc _ h2, sub_self, abs_zero]

end MobilityMatters.Survey.CollaborativeExploration.LayeredTree
