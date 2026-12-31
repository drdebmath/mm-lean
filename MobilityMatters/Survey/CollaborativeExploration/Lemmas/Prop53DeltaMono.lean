module

public import MobilityMatters.Survey.CollaborativeExploration.Lemmas.Prop53Pot
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.Field.Basic

@[expose] public section

/-!
# [Cosson2025Asynchronous] Prop. 5.3: `δ` under deletions and forks

Hub task #3000 piece (Cos25 v2 §5.2 p.13). A deletion `L' ⊆ L` can only raise `δ` on the surviving
subtree (every `c⁺` on the path drops or stays, and stays positive); a one-level fork leaves `δ`
unchanged on the old subtree `T(L)`.

| Lean | content | status |
|---|---|---|
| `delta_le_of_subset` | `L' ⊆ L`, `u ∈ T(L')` → `δ_u(L) ≤ δ_u(L')` | PROVED |
| `delta_fork` | fork `L → L'` of `F`, `u ∈ T(L)` → `δ_u(L') = δ_u(L)` | PROVED |
-/

namespace MobilityMatters.Survey.CollaborativeExploration.LayeredTree

/-- `T(L)` is monotone in `L`. -/
theorem dm_active_mono {L L' : Finset Node} (h : L' ⊆ L) : active L' ⊆ active L := by
  intro u hu
  rcases pot_mem_active.1 hu with ⟨ℓ, hℓ, hp⟩
  exact pot_mem_active.2 ⟨ℓ, h hℓ, hp⟩

/-- The first `k` entries of a path `u` form a prefix of `u`. Used to pass from a node of `T(L)` to its ancestors in `dm_active_take`, `dm_take_succ_mem` and `dm_fork_cplus`. -/
theorem dm_take_prefix (u : Node) (k : ℕ) : u.take k <+: u :=
  ⟨u.drop k, List.take_append_drop k u⟩

/-- `T(L)` is prefix-closed: every ancestor `u[:k]` of a node `u ∈ T(L)` is again in `T(L)`. Guarantees the ancestors on the path to `u` are active, as `delta` needs. -/
theorem dm_active_take {L : Finset Node} {u : Node} (hu : u ∈ active L) (k : ℕ) :
    u.take k ∈ active L := by
  rcases pot_mem_active.1 hu with ⟨ℓ, hℓ, hp⟩
  exact pot_mem_active.2 ⟨ℓ, hℓ, (dm_take_prefix u k).trans hp⟩

/-- On the path to `u ∈ T(L)`, `u[:k+1]` is a child of `u[:k]` in `T(L)`. -/
theorem dm_take_succ_mem {L : Finset Node} {u : Node} (hu : u ∈ active L) {k : ℕ}
    (hk : k < u.length) :
    u.take (k + 1) ∈
      (active L).filter (fun v => v.length = (u.take k).length + 1 ∧ u.take k <+: v) := by
  rw [Finset.mem_filter]
  refine ⟨dm_active_take hu (k + 1), ?_, ?_⟩
  · simp only [List.length_take]
    omega
  · exact List.prefix_of_prefix_length_le (dm_take_prefix u k) (dm_take_prefix u (k + 1))
      (by simp only [List.length_take]; omega)

/-- For `u ∈ T(L)` and `k < |u|`, `c⁺_L(u[:k]) > 0`, since `u[:k+1]` is a child. Makes each factor `1/c⁺` of `δ` well defined and lets `delta_le_of_subset` compare them. -/
theorem dm_cplus_pos {L : Finset Node} {u : Node} (hu : u ∈ active L) {k : ℕ}
    (hk : k < u.length) : 0 < cplus L (u.take k) :=
  Finset.card_pos.2 ⟨_, dm_take_succ_mem hu hk⟩

/-- Deleting leaves can only raise `δ`: if `L' ⊆ L` and `u ∈ T(L')`, then `δ_u(L) ≤ δ_u(L')`. Each `c⁺` on the path to `u` stays positive and does not increase, so each factor `1/c⁺` does not decrease. Deletion case of Prop. 5.3. -/
theorem delta_le_of_subset {L L' : Finset Node} (hsub : L' ⊆ L) (u : Node) (hu : u ∈ active L') :
    delta L u ≤ delta L' u := by
  have hu' : u ∈ active L := dm_active_mono hsub hu
  unfold delta
  simp only [hu, hu', ↓reduceIte]
  refine Finset.prod_le_prod₀ (fun k _ => inv_nonneg.2 (Nat.cast_nonneg _)) (fun k hk => ?_)
  have hk' : k < u.length := Finset.mem_range.1 hk
  have h1 : (0 : ℝ) < cplus L' (u.take k) := Nat.cast_pos.2 (dm_cplus_pos hu hk')
  have h2 : (cplus L' (u.take k) : ℝ) ≤ cplus L (u.take k) :=
    Nat.cast_le.2 (Finset.card_le_card (Finset.filter_subset_filter _ (dm_active_mono hsub)))
  exact inv_anti₀ h1 h2

/-- A fork keeps the old subtree: `T(L) ⊆ T(L')`. -/
theorem dm_fork_active {L L' F : Finset Node} (hF : IsFork L L' F) : active L ⊆ active L' := by
  intro u hu
  rcases pot_mem_active.1 hu with ⟨ℓ, hℓ, hp⟩
  by_cases hℓF : ℓ ∈ F
  · rcases hF.2.2.2.1 ℓ hℓF with ⟨i, hi⟩
    exact pot_mem_active.2 ⟨ℓ ++ [i], hi, hp.trans (List.prefix_append ℓ [i])⟩
  · exact pot_mem_active.2 ⟨ℓ, hF.2.2.1 (Finset.mem_sdiff.2 ⟨hℓ, hℓF⟩), hp⟩

/-- A fork does not change `c⁺` at a strict ancestor of a node of `T(L)`: a new child `ℓ ++ [i]`
would make the forked leaf `ℓ ∈ L` a strict prefix of a node of `T(L)`, against the antichain. -/
theorem dm_fork_cplus {L L' F : Finset Node} (hL : IsLayer L) (hF : IsFork L L' F)
    {u : Node} (hu : u ∈ active L) {k : ℕ} (hk : k < u.length) :
    cplus L' (u.take k) = cplus L (u.take k) := by
  unfold cplus
  congr 1
  ext v
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hv, hlen, hav⟩
    refine ⟨?_, hlen, hav⟩
    rcases pot_mem_active.1 hv with ⟨m, hm, hvm⟩
    rcases hF.2.2.2.2 m hm with hm' | ⟨ℓ, hℓF, i, rfl⟩
    · exact pot_mem_active.2 ⟨m, (Finset.mem_sdiff.1 hm').1, hvm⟩
    · have hℓL : ℓ ∈ L := hF.1 hℓF
      have hℓp : ℓ <+: ℓ ++ [i] := List.prefix_append ℓ [i]
      by_cases hle : v.length ≤ ℓ.length
      · exact pot_mem_active.2 ⟨ℓ, hℓL, List.prefix_of_prefix_length_le hvm hℓp hle⟩
      · exfalso
        have hvl : v.length ≤ ℓ.length + 1 := by
          have h := hvm.length_le
          simp only [List.length_append, List.length_singleton] at h
          exact h
        have hal : (u.take k).length = ℓ.length := by omega
        have haℓ : u.take k <+: ℓ := List.prefix_of_prefix_length_le (hav.trans hvm) hℓp hal.le
        have hae : u.take k = ℓ := haℓ.eq_of_length hal
        rcases pot_mem_active.1 hu with ⟨ℓ₀, hℓ₀, hu₀⟩
        have hℓu : ℓ <+: u := by
          rw [← hae]
          exact dm_take_prefix u k
        have h₀ : ℓ = ℓ₀ := hL ℓ hℓL ℓ₀ hℓ₀ (hℓu.trans hu₀)
        have h1 : u.length ≤ ℓ.length := by
          rw [h₀]
          exact hu₀.length_le
        have h2 : (u.take k).length = k := by
          simp only [List.length_take]
          omega
        omega
  · rintro ⟨hv, hlen, hav⟩
    exact ⟨dm_fork_active hF hv, hlen, hav⟩

/-- A fork leaves `δ` unchanged on the old subtree: if `L'` is obtained from the layer `L` by forking `F` and `u ∈ T(L)`, then `δ_u(L') = δ_u(L)`. Follows from `dm_fork_cplus`, which shows `c⁺` is unchanged at each strict ancestor. Fork case of Prop. 5.3. -/
theorem delta_fork {L L' F : Finset Node} (hL : IsLayer L) (hL' : IsLayer L') (hF : IsFork L L' F)
    (u : Node) (hu : u ∈ active L) : delta L' u = delta L u := by
  have _hL' := hL'
  have hu' : u ∈ active L' := dm_fork_active hF hu
  unfold delta
  simp only [hu, hu', ↓reduceIte]
  exact Finset.prod_congr rfl
    (fun k hk => by rw [dm_fork_cplus hL hF hu (Finset.mem_range.1 hk)])

end MobilityMatters.Survey.CollaborativeExploration.LayeredTree
