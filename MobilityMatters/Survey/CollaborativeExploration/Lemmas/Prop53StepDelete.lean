module

public import MobilityMatters.Survey.CollaborativeExploration.Lemmas.Prop53Pot
public import MobilityMatters.Survey.CollaborativeExploration.Lemmas.Prop53Delta
public import MobilityMatters.Survey.CollaborativeExploration.Lemmas.Prop53DeltaMono
public import MobilityMatters.Survey.CollaborativeExploration.Lemmas.Prop53Argmin
public import MobilityMatters.Survey.CollaborativeExploration.Lemmas.Prop53Prop5

@[expose] public section

/-!
# [Cosson2025Asynchronous] Prop. 5.3: inequality (9) for a batch leaf deletion

Hub task #3000 piece (Cos25 v2 §5.2 pp.12-13, "Proof of (9) in leaf deletions", here for a set of
deleted leaves `L \ L'`). The relaxation (10) over `X(L)` has a tie-broken minimiser `z̄`
(`tieMin_exists`) with `z̄_ℓ ≤ (2 x_ℓ(t) - δ_ℓ(t))_+ = 0` at the deleted leaves (`tieMin_le` with data
layer `L' ⊆ L`), so `z̄ ∈ X(L')` and the minimiser `z(t)` of (7) satisfies (11)
`OT↑(z(t-1), z(t)) + D(t, z(t)) ≤ D(t, z(t-1))`. Then `A ≤ Σ_u δ_u(t) - δ_u(t-1)` (killed nodes and
`delta_le_of_subset`) and `B ≤ 2 OT(x(t-1), x(t))`.

| Lean | content | status |
|---|---|---|
| `step_delete` | (9) for `L' ⊆ L` | PROVED |
| `sd_pot_change` | parts A and B: `D` under `δ(L) → δ(L')`, `x → x'` at fixed `z` | PROVED |
| `sd_term`, `sd_not_active`, `sd_delta_zero` | helpers | PROVED |
-/

namespace MobilityMatters.Survey.CollaborativeExploration.LayeredTree

/-- `max(a, 0) ≤ max(b, 0) + r` when `a - b ≤ r` and either `a ≥ 0` or `r ≥ 0`. -/
theorem sd_term {a b r : ℝ} (hab : a - b ≤ r) (h : 0 ≤ a ∨ 0 ≤ r) :
    max a 0 ≤ max b 0 + r := by
  rcases h with h | h
  · rw [max_eq_left h]
    linarith [le_max_left b 0]
  · exact max_le (by linarith [le_max_left b 0]) (by linarith [le_max_right b 0])

/-- A deleted leaf `ℓ ∈ L \ L'` is not in the surviving subtree `T(L')`. -/
theorem sd_not_active {L L' : Finset Node} (hL : IsLayer L) (hsub : L' ⊆ L) {ℓ : Node}
    (hℓ : ℓ ∈ L) (hℓ' : ℓ ∉ L') : ℓ ∉ active L' := by
  intro h
  rcases pot_mem_active.1 h with ⟨m, hm, hp⟩
  exact hℓ' (by rw [hL ℓ hℓ m (hsub hm) hp]; exact hm)

/-- If a node `u` is not in the active subtree `T(L)` of the layer `L`, its deficit `δ_u`
(`delta L u`) is `0`. -/
theorem sd_delta_zero {L : Finset Node} {u : Node} (hu : u ∉ active L) : delta L u = 0 := by
  unfold delta
  simp [hu]

/-- Parts (b) and (c): changing `δ(L)` to `δ(L')` and `x = cfg L q0` to `x' = cfg L' q` at fixed
`z = cfg L p0` raises the potential by at most `Σ δ(L') - Σ δ(L) + 2 OT(x, x')`. -/
theorem sd_pot_change {L L' : Finset Node} (hsub : L' ⊆ L) {p0 q0 q : Node → ℝ}
    (hp0 : IsDist L p0) :
    Pot L p0 L' q ≤ Pot L p0 L q0 + 2 * OT L q0 L' q + (dsum L' - dsum L) := by
  have hA : active L' ⊆ active L := dm_active_mono hsub
  have hU : active L ∪ active L' = active L := Finset.union_eq_left.2 hA
  have hd' : dsum L' = ∑ u ∈ active L, delta L' u := by
    unfold dsum
    exact Finset.sum_subset hA (fun u _ hu => sd_delta_zero hu)
  have hds : dsum L = ∑ u ∈ active L, delta L u := rfl
  have hP1 : Pot L p0 L' q =
      ∑ u ∈ active L, max (cfg L p0 u + delta L' u - 2 * cfg L' q u) 0 := by
    unfold Pot
    rw [hU]
  have hP0 : Pot L p0 L q0 =
      ∑ u ∈ active L, max (cfg L p0 u + delta L u - 2 * cfg L q0 u) 0 := by
    unfold Pot
    rw [Finset.union_self]
  have hO : OT L q0 L' q = ∑ u ∈ active L, |cfg L q0 u - cfg L' q u| := by
    unfold OT
    rw [hU]
  calc Pot L p0 L' q
      = ∑ u ∈ active L, max (cfg L p0 u + delta L' u - 2 * cfg L' q u) 0 := hP1
    _ ≤ ∑ u ∈ active L, (max (cfg L p0 u + delta L u - 2 * cfg L q0 u) 0 +
          (2 * |cfg L q0 u - cfg L' q u| + (delta L' u - delta L u))) := by
        refine Finset.sum_le_sum fun u _ => ?_
        have habs := le_abs_self (cfg L q0 u - cfg L' q u)
        have habs0 := abs_nonneg (cfg L q0 u - cfg L' q u)
        by_cases hu' : u ∈ active L'
        · have hδ := delta_le_of_subset hsub u hu'
          exact sd_term (by linarith) (Or.inr (by linarith))
        · have hz := cfg_nonneg L p0 hp0 u
          rw [sd_delta_zero hu', cfg_eq_zero_of_not_mem_active L' q u hu'] at *
          exact sd_term (by linarith) (Or.inl (by linarith))
    _ = Pot L p0 L q0 + 2 * OT L q0 L' q + (dsum L' - dsum L) := by
        rw [hP0, hO, hd', hds, Finset.sum_add_distrib, Finset.sum_add_distrib,
          Finset.sum_sub_distrib, Finset.mul_sum, add_assoc]

/-- Inequality (9) of Prop. 5.3 for a batch leaf deletion `L' ⊆ L` (both layers, `L'` nonempty).
Given `p0` a distribution on `L` (`IsDistOn L p0`), `q0` a distribution on `L` (kept only for the
consumer), `q` a distribution on `L'`, and `p` a minimiser of the objective (7) `Obj L p0 L' L' q`
over distributions on `L'` (`hp : IsArgmin L p0 L' L' q p`), the transport cost from `p0` to `p`
plus the potential of `p` against `q` is at most the potential of `p0` against `q0`, plus
`2 OT(q0, q)`, plus the change `dsum L' - dsum L` in total deficit. -/
theorem step_delete {L L' : Finset Node} (hL : IsLayer L) (hL' : IsLayer L') (hne' : L'.Nonempty)
    (hsub : L' ⊆ L) {p0 q0 q p : Node → ℝ} (hp0 : IsDistOn L p0) (hq0 : IsDist L q0)
    (hq : IsDist L' q) (hp : IsArgmin L p0 L' L' q p) :
    OTup L p0 L' p + Pot L' p L' q ≤ Pot L p0 L q0 + 2 * OT L q0 L' q + (dsum L' - dsum L) := by
  -- `q0` need not be a distribution: (b) and (c) hold termwise (`hq0` is kept for the consumer).
  have _hq0 : IsDist L q0 := hq0
  have hne : L.Nonempty := hne'.mono hsub
  obtain ⟨z, hz⟩ := tieMin_exists L p0 hne L' q
  have hzle := tieMin_le hL hL' hne' hsub hq hz
  have hzD : IsDistOn L z := hz.1.1
  have hA : active L' ⊆ active L := dm_active_mono hsub
  -- (a) the relaxed minimiser vanishes on the deleted leaves
  have hz0 : ∀ v, v ∉ L' → z v = 0 := by
    intro v hv
    by_cases hvL : v ∈ L
    · have hna := sd_not_active hL hsub hvL hv
      have h1 := hzle v hvL
      rw [cfg_eq_zero_of_not_mem_active L' q v hna, sd_delta_zero hna] at h1
      simp only [mul_zero, sub_zero, max_self] at h1
      have h2 := hzD.1.1 v hvL
      linarith
    · exact hzD.2 v hvL
  have hzD' : IsDistOn L' z := by
    refine ⟨⟨fun ℓ hℓ => hzD.1.1 ℓ (hsub hℓ), ?_⟩, hz0⟩
    rw [Finset.sum_subset hsub (fun v _ hv => hz0 v hv)]
    exact hzD.1.2
  have hcfg : ∀ u, cfg L' z u = cfg L z u := fun u =>
    Finset.sum_subset (Finset.filter_subset_filter _ hsub) (fun v hv hv' =>
      hz0 v (fun h => hv' (Finset.mem_filter.2 ⟨h, (Finset.mem_filter.1 hv).2⟩)))
  have hObj : Obj L p0 L' L' q z = Obj L p0 L L' q z := by
    unfold Obj OTup Pot
    rw [Finset.union_eq_left.2 hA, Finset.union_self, Finset.union_self]
    simp only [hcfg]
    congr 1
    refine Finset.sum_subset hA (fun u _ hu => ?_)
    rw [← hcfg u, cfg_eq_zero_of_not_mem_active L' z u hu, cfg_eq_zero_of_not_mem_active L' q u hu,
      sd_delta_zero hu]
    simp
  have h1 : Obj L p0 L' L' q p ≤ Obj L p0 L' L' q z := hp.2 z hzD'
  have h2 : Obj L p0 L L' q z ≤ Obj L p0 L L' q p0 := hz.1.2 p0 hp0
  have h3 : Obj L p0 L L' q p0 = Pot L p0 L' q := by
    unfold Obj
    rw [OTup_self, zero_add]
  have h4 := sd_pot_change hsub (q0 := q0) (q := q) hp0.1
  have h5 : OTup L p0 L' p + Pot L' p L' q = Obj L p0 L' L' q p := rfl
  linarith

end MobilityMatters.Survey.CollaborativeExploration.LayeredTree
