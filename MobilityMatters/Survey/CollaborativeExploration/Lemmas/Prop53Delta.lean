module

public import MobilityMatters.Survey.CollaborativeExploration.Lemmas.Prop53Pot
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.Field.Basic

@[expose] public section

/-!
# [Cosson2025Asynchronous] Prop. 5.3: the random-DFS configuration `δ(L)` and Lemma B.1

Hub task #3000 piece (Cos25 v2 §5.2 p.10-11 and Lemma B.1 p.18). `δ(L)` is a configuration of a
distribution on the layer `L` (`cfg_delta`, `delta_isDist`), and `δ_ℓ ≥ 2^(1-|L|)` at every leaf
(`delta_lower`: `Σ_{a ancestor of ℓ} (c⁺_a - 1) ≤ |L| - 1` and Lemma B.1 `∏ c_i ≤ 2^(Σ (c_i - 1))`).

| Lean | content | status |
|---|---|---|
| `delta_nonneg`, `delta_child` | `δ ≥ 0`; `δ_{u·i} = δ_u / c⁺_u` | PROVED |
| `cfg_delta`, `delta_isDist` | `δ(L)` is the configuration of a distribution on `L` | PROVED |
| `delta_lower` | `δ_ℓ ≥ 1 / 2^(|L| - 1)` (Lemma B.1) | PROVED |
| `dsum_le`, `dsum_root` | `Σ_u δ_u ≤ 1 + max depth`; `= 1` at the root layer | PROVED |
-/

namespace MobilityMatters.Survey.CollaborativeExploration.LayeredTree

/-- The random-DFS configuration `δ(L)` is nonnegative at every node: it is a product of inverses of natural-number casts, or `0` off `T(L)`. Gives the nonnegativity half of `delta_isDist`. -/
theorem delta_nonneg (L : Finset Node) (u : Node) : 0 ≤ delta L u := by
  unfold delta
  split
  · exact Finset.prod_nonneg (fun _ _ => inv_nonneg.2 (Nat.cast_nonneg _))
  · exact le_refl 0

/-- A prefix of a list by `take`. -/
theorem pd_take_prefix (k : ℕ) (l : Node) : l.take k <+: l := ⟨l.drop k, List.take_append_drop k l⟩

/-- Taking at most `|u|` entries of `u ++ [i]` only sees `u`. -/
theorem pd_take_append (u : Node) (i : ℕ) {k : ℕ} (hk : k ≤ u.length) :
    (u ++ [i]).take k = u.take k := by
  have h1 : (u ++ [i]).take k <+: u ++ [i] := pd_take_prefix k _
  have h2 : u.take k <+: u ++ [i] := (pd_take_prefix k u).trans ⟨[i], rfl⟩
  have hl1 : ((u ++ [i]).take k).length = k := by
    simp only [List.length_take, List.length_append, List.length_singleton]
    omega
  have hl2 : (u.take k).length = k := by
    simp only [List.length_take]
    omega
  exact (List.prefix_of_prefix_length_le h1 h2 (by omega)).eq_of_length (by omega)

/-- Recursion for `δ(L)`: for a child `u ++ [i]` in `T(L)`, `δ_{u·i} = δ_u / c⁺_u`, i.e. the mass of `u` is split evenly among its children. Used in `pd_cfg_aux` to show `δ(L)` is a configuration. -/
theorem delta_child (L : Finset Node) (u : Node) (i : ℕ) (h : u ++ [i] ∈ active L) :
    delta L (u ++ [i]) = delta L u * ((cplus L u : ℝ))⁻¹ := by
  have hu : u ∈ active L := by
    obtain ⟨ℓ, hℓ, hp⟩ := pot_mem_active.1 h
    exact pot_mem_active.2 ⟨ℓ, hℓ, (show u <+: u ++ [i] from ⟨[i], rfl⟩).trans hp⟩
  have hlen : (u ++ [i]).length = u.length + 1 := by
    simp only [List.length_append, List.length_singleton]
  have hself : u.take u.length = u :=
    (pd_take_prefix u.length u).eq_of_length (by simp only [List.length_take]; omega)
  have hp : ∏ k ∈ Finset.range u.length, ((cplus L ((u ++ [i]).take k) : ℝ))⁻¹ =
      ∏ k ∈ Finset.range u.length, ((cplus L (u.take k) : ℝ))⁻¹ :=
    Finset.prod_congr rfl (fun k hk => by rw [pd_take_append u i (Finset.mem_range.1 hk).le])
  unfold delta
  simp only [h, hu, ↓reduceIte]
  rw [hlen, Finset.prod_range_succ, hp, pd_take_append u i (le_refl u.length), hself]

/-- The children of `u` in `T(L)`; `cplus L u` is their number. -/
noncomputable def pdC (L : Finset Node) (u : Node) : Finset Node :=
  (active L).filter fun v => v.length = u.length + 1 ∧ u <+: v

/-- Membership in the children set `pdC L u`: `v` lies in `T(L)`, has length `|u| + 1` and extends `u`. -/
theorem pd_mem_C {L : Finset Node} {u v : Node} :
    v ∈ pdC L u ↔ v ∈ active L ∧ v.length = u.length + 1 ∧ u <+: v := by
  unfold pdC
  exact Finset.mem_filter

/-- The child count `cplus L u` (`c⁺_u`) equals the cardinality of `pdC L u`; lets counting arguments on children rewrite `cplus`. -/
theorem pd_cplus_eq (L : Finset Node) (u : Node) : cplus L u = (pdC L u).card := rfl

/-- A child is `u ++ [i]`. -/
theorem pd_child_eq {u v : Node} (hl : v.length = u.length + 1) (hp : u <+: v) :
    ∃ i : ℕ, v = u ++ [i] := by
  obtain ⟨t, rfl⟩ := hp
  rw [List.length_append] at hl
  rcases t with _ | ⟨i, _ | ⟨j, t⟩⟩
  · simp only [List.length_nil] at hl
    omega
  · exact ⟨i, rfl⟩
  · simp only [List.length_cons] at hl
    omega

/-- Nodes of `T(L)` are no deeper than the deepest leaf. -/
theorem pd_len_le {L : Finset Node} {u : Node} (hu : u ∈ active L) :
    u.length ≤ L.sup List.length := by
  obtain ⟨ℓ, hℓ, hp⟩ := pot_mem_active.1 hu
  exact hp.length_le.trans (Finset.le_sup (f := List.length) hℓ)

/-- The induction behind `cfg_delta`, on `max depth - |u|`. -/
theorem pd_cfg_aux {L : Finset Node} (hL : IsLayer L) (n : ℕ) :
    ∀ u ∈ active L, L.sup List.length - u.length = n → cfg L (delta L) u = delta L u := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro u hu hn
  by_cases huL : u ∈ L
  · exact cfg_of_mem_layer hL _ huL
  · have hsplit : L.filter (fun ℓ => u <+: ℓ) =
        (pdC L u).biUnion (fun v => L.filter (fun ℓ => v <+: ℓ)) := by
      ext ℓ
      rw [Finset.mem_filter, Finset.mem_biUnion]
      constructor
      · rintro ⟨hℓ, hup⟩
        have hne : u ≠ ℓ := fun h => huL (by rw [h]; exact hℓ)
        have hlt : u.length < ℓ.length := by
          rcases Nat.lt_or_ge u.length ℓ.length with h | h
          · exact h
          · exact absurd (hup.eq_of_length (le_antisymm hup.length_le h)) hne
        refine ⟨ℓ.take (u.length + 1), ?_, Finset.mem_filter.2 ⟨hℓ, pd_take_prefix _ ℓ⟩⟩
        refine pd_mem_C.2 ⟨pot_mem_active.2 ⟨ℓ, hℓ, pd_take_prefix _ ℓ⟩, ?_, ?_⟩
        · rw [List.length_take]
          omega
        · exact List.prefix_of_prefix_length_le hup (pd_take_prefix _ ℓ)
            (by rw [List.length_take]; omega)
      · rintro ⟨v, hv, hvℓ⟩
        rw [Finset.mem_filter] at hvℓ
        exact ⟨hvℓ.1, (pd_mem_C.1 hv).2.2.trans hvℓ.2⟩
    have hdisj : ((pdC L u : Finset Node) : Set Node).PairwiseDisjoint
        (fun v => L.filter (fun ℓ => v <+: ℓ)) := by
      intro v₁ h₁ v₂ h₂ hne
      refine Finset.disjoint_left.2 ?_
      intro ℓ hℓ1 hℓ2
      have a1 := (Finset.mem_filter.1 hℓ1).2
      have a2 := (Finset.mem_filter.1 hℓ2).2
      have l1 := (pd_mem_C.1 (Finset.mem_coe.1 h₁)).2.1
      have l2 := (pd_mem_C.1 (Finset.mem_coe.1 h₂)).2.1
      exact hne ((List.prefix_of_prefix_length_le a1 a2 (by omega)).eq_of_length (by omega))
    have hcpos : 0 < (pdC L u).card := by
      obtain ⟨ℓ, hℓ, hup⟩ := pot_mem_active.1 hu
      have hm : ℓ ∈ (pdC L u).biUnion (fun v => L.filter (fun ℓ => v <+: ℓ)) := by
        rw [← hsplit]
        exact Finset.mem_filter.2 ⟨hℓ, hup⟩
      obtain ⟨v, hv, -⟩ := Finset.mem_biUnion.1 hm
      exact Finset.card_pos.2 ⟨v, hv⟩
    calc cfg L (delta L) u = ∑ ℓ ∈ L.filter (fun ℓ => u <+: ℓ), delta L ℓ := rfl
      _ = ∑ v ∈ pdC L u, cfg L (delta L) v := by
          rw [hsplit, Finset.sum_biUnion hdisj]
          rfl
      _ = ∑ v ∈ pdC L u, delta L u * ((cplus L u : ℝ))⁻¹ := by
          refine Finset.sum_congr rfl (fun v hv => ?_)
          obtain ⟨hva, hvl, hvp⟩ := pd_mem_C.1 hv
          have hle := pd_len_le hva
          rw [ih (L.sup List.length - v.length) (by omega) v hva rfl]
          obtain ⟨i, rfl⟩ := pd_child_eq hvl hvp
          exact delta_child L u i hva
      _ = delta L u := by
          rw [Finset.sum_const, nsmul_eq_mul, ← pd_cplus_eq]
          have hc : ((cplus L u : ℕ) : ℝ) ≠ 0 := by
            rw [pd_cplus_eq]
            exact_mod_cast hcpos.ne'
          rw [mul_left_comm, mul_inv_cancel₀ hc, mul_one]

/-- `δ(L)` is a configuration: on `T(L)` it is the configuration of its own restriction to `L`. -/
theorem cfg_delta {L : Finset Node} (hL : IsLayer L) (u : Node) (hu : u ∈ active L) :
    cfg L (delta L) u = delta L u := by
  exact pd_cfg_aux hL _ u hu rfl

/-- For a layer `L` that is nonempty, `δ(L)` is a distribution on `L`: nonnegative with total mass `1` (the configuration at the root `[]` equals `δ` there, which is `1`). Basis of the `δ(L)` construction of Prop. 5.3. -/
theorem delta_isDist {L : Finset Node} (hL : IsLayer L) (hne : L.Nonempty) :
    IsDist L (delta L) := by
  refine ⟨fun ℓ _ => delta_nonneg L ℓ, ?_⟩
  obtain ⟨ℓ, hℓ⟩ := hne
  have h0 : ([] : Node) ∈ active L := pot_mem_active.2 ⟨ℓ, hℓ, List.nil_prefix⟩
  rw [← cfg_root, cfg_delta hL [] h0]
  simp only [delta, h0, ↓reduceIte, List.length_nil, Finset.range_zero, Finset.prod_empty]

/-- `c ≤ 2^(c-1)` (termwise Lemma B.1). -/
theorem pd_succ_le_two_pow : ∀ m : ℕ, m + 1 ≤ 2 ^ m
  | 0 => by norm_num
  | m + 1 => by
    rw [pow_succ]
    have := pd_succ_le_two_pow m
    omega

theorem pd_le_pow (c : ℕ) : c ≤ 2 ^ (c - 1) := by
  rcases c with _ | m
  · exact Nat.zero_le _
  · rw [Nat.add_sub_cancel]
    exact pd_succ_le_two_pow m

/-- Cos25 Lemma B.1 (p.18): `∏ c_i ≤ 2^(Σ (c_i - 1))`. -/
theorem pd_lemmaB1 (c : ℕ → ℕ) :
    ∀ n : ℕ, ∏ k ∈ Finset.range n, c k ≤ 2 ^ (∑ k ∈ Finset.range n, (c k - 1))
  | 0 => by simp
  | n + 1 => by
    rw [Finset.prod_range_succ, Finset.sum_range_succ, pow_add]
    exact Nat.mul_le_mul (pd_lemmaB1 c n) (pd_le_pow (c n))

/-- The leaves of `L` below the ancestor `ℓ[:k]` of `ℓ` but not below `ℓ[:k+1]`. -/
def pdS (L : Finset Node) (ℓ : Node) (k : ℕ) : Finset Node :=
  L.filter fun m => ℓ.take k <+: m ∧ ¬ ℓ.take (k + 1) <+: m

theorem pd_mem_S {L : Finset Node} {ℓ m : Node} {k : ℕ} :
    m ∈ pdS L ℓ k ↔ m ∈ L ∧ ℓ.take k <+: m ∧ ¬ ℓ.take (k + 1) <+: m := by
  unfold pdS
  exact Finset.mem_filter

/-- Every ancestor `ℓ[:k]`, `k < |ℓ|`, of a leaf has a child in `T(L)`. -/
theorem pd_cplus_pos {L : Finset Node} {ℓ : Node} (hℓ : ℓ ∈ L) {k : ℕ} (hk : k < ℓ.length) :
    0 < cplus L (ℓ.take k) := by
  rw [pd_cplus_eq]
  refine Finset.card_pos.2 ⟨ℓ.take (k + 1), pd_mem_C.2 ⟨pot_mem_active.2 ⟨ℓ, hℓ, pd_take_prefix _ ℓ⟩,
    ?_, ?_⟩⟩
  · simp only [List.length_take]
    omega
  · exact List.prefix_of_prefix_length_le (pd_take_prefix _ ℓ) (pd_take_prefix _ ℓ)
      (by simp only [List.length_take]; omega)

/-- Cos25 p.11: `Σ_{k < |ℓ|} (c⁺_{ℓ[:k]} - 1) ≤ |L| - 1`. -/
theorem pd_sum_le {L : Finset Node} {ℓ : Node} (hℓ : ℓ ∈ L) :
    ∑ k ∈ Finset.range ℓ.length, (cplus L (ℓ.take k) - 1) ≤ L.card - 1 := by
  have h1 : ∀ k ∈ Finset.range ℓ.length, cplus L (ℓ.take k) - 1 ≤ (pdS L ℓ k).card := by
    intro k hk
    have hk' : k < ℓ.length := Finset.mem_range.1 hk
    have hlen : (ℓ.take (k + 1)).length = k + 1 := by
      rw [List.length_take]
      omega
    have hsub : pdC L (ℓ.take k) ⊆
        insert (ℓ.take (k + 1)) ((pdS L ℓ k).image (fun m => m.take (k + 1))) := by
      intro v hv
      obtain ⟨hva, hvl, hvp⟩ := pd_mem_C.1 hv
      have hvl' : v.length = k + 1 := by
        rw [hvl, List.length_take]
        omega
      by_cases he : v = ℓ.take (k + 1)
      · rw [he]
        exact Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem (Finset.mem_image.2 ?_)
        obtain ⟨m, hm, hvm⟩ := pot_mem_active.1 hva
        refine ⟨m, pd_mem_S.2 ⟨hm, hvp.trans hvm, fun hlm => he ?_⟩, ?_⟩
        · exact (List.prefix_of_prefix_length_le hvm hlm (by omega)).eq_of_length (by omega)
        · calc m.take (k + 1) = m.take v.length := by rw [hvl']
            _ = v := (List.prefix_iff_eq_take.1 hvm).symm
    have hc := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    have hi := Finset.card_image_le (s := pdS L ℓ k) (f := fun m => m.take (k + 1))
    rw [pd_cplus_eq]
    omega
  have hd : ((Finset.range ℓ.length : Finset ℕ) : Set ℕ).PairwiseDisjoint (pdS L ℓ) := by
    intro k hk j hj hne
    refine Finset.disjoint_left.2 ?_
    intro m hmk hmj
    obtain ⟨-, hk1, hk2⟩ := pd_mem_S.1 hmk
    obtain ⟨-, hj1, hj2⟩ := pd_mem_S.1 hmj
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact hk2 ((List.prefix_of_prefix_length_le (pd_take_prefix (k + 1) ℓ)
        (pd_take_prefix j ℓ) (by simp only [List.length_take]; omega)).trans hj1)
    · exact hj2 ((List.prefix_of_prefix_length_le (pd_take_prefix (j + 1) ℓ)
        (pd_take_prefix k ℓ) (by simp only [List.length_take]; omega)).trans hk1)
  have h3 : (Finset.range ℓ.length).biUnion (pdS L ℓ) ⊆ L.erase ℓ := by
    intro m hm
    obtain ⟨k, -, hmk⟩ := Finset.mem_biUnion.1 hm
    obtain ⟨hmL, -, hk2⟩ := pd_mem_S.1 hmk
    refine Finset.mem_erase.2 ⟨fun hml => hk2 ?_, hmL⟩
    rw [hml]
    exact pd_take_prefix _ ℓ
  calc ∑ k ∈ Finset.range ℓ.length, (cplus L (ℓ.take k) - 1)
      ≤ ∑ k ∈ Finset.range ℓ.length, (pdS L ℓ k).card := Finset.sum_le_sum h1
    _ = ((Finset.range ℓ.length).biUnion (pdS L ℓ)).card := (Finset.card_biUnion hd).symm
    _ ≤ (L.erase ℓ).card := Finset.card_le_card h3
    _ = L.card - 1 := Finset.card_erase_of_mem hℓ

/-- Cos25 p.11 with Lemma B.1: `δ_ℓ(L) ≥ 2^(1-|L|)` at every leaf `ℓ ∈ L`. -/
theorem delta_lower {L : Finset Node} (hL : IsLayer L) {ℓ : Node} (hℓ : ℓ ∈ L) :
    1 / (2 : ℝ) ^ (L.card - 1) ≤ delta L ℓ := by
  have _hL := hL
  have hℓa : ℓ ∈ active L := pot_mem_active.2 ⟨ℓ, hℓ, List.prefix_refl ℓ⟩
  have hP : 0 < ∏ k ∈ Finset.range ℓ.length, cplus L (ℓ.take k) :=
    Finset.prod_pos (fun k hk => pd_cplus_pos hℓ (Finset.mem_range.1 hk))
  have hB : ∏ k ∈ Finset.range ℓ.length, cplus L (ℓ.take k) ≤ 2 ^ (L.card - 1) :=
    (pd_lemmaB1 (fun k => cplus L (ℓ.take k)) ℓ.length).trans
      (Nat.pow_le_pow_right (by norm_num) (pd_sum_le hℓ))
  have hd : delta L ℓ =
      1 / (((∏ k ∈ Finset.range ℓ.length, cplus L (ℓ.take k) : ℕ)) : ℝ) := by
    unfold delta
    simp only [hℓa, ↓reduceIte]
    rw [Nat.cast_prod, Finset.prod_inv_distrib, one_div]
  rw [hd]
  apply one_div_le_one_div_of_le
  · exact_mod_cast hP
  · exact_mod_cast hB

theorem dsum_le {L : Finset Node} (hL : IsLayer L) (hne : L.Nonempty) :
    dsum L ≤ 1 + ((L.sup List.length : ℕ) : ℝ) := by
  have h1 : dsum L = cfgSum L (delta L) := by
    unfold dsum cfgSum
    exact Finset.sum_congr rfl (fun u hu => (cfg_delta hL u hu).symm)
  rw [h1, cfgSum_eq]
  have hD := delta_isDist hL hne
  calc ∑ ℓ ∈ L, delta L ℓ * ((ℓ.length : ℝ) + 1)
      ≤ ∑ ℓ ∈ L, delta L ℓ * (((L.sup List.length : ℕ) : ℝ) + 1) := by
        refine Finset.sum_le_sum (fun ℓ hℓ => ?_)
        refine mul_le_mul_of_nonneg_left ?_ (delta_nonneg L ℓ)
        have h2 : ℓ.length ≤ L.sup List.length := Finset.le_sup (f := List.length) hℓ
        have h3 : (ℓ.length : ℝ) ≤ ((L.sup List.length : ℕ) : ℝ) := by exact_mod_cast h2
        linarith
    _ = 1 + ((L.sup List.length : ℕ) : ℝ) := by
        rw [← Finset.sum_mul, hD.2]
        ring

theorem dsum_root : dsum {[]} = 1 := by
  unfold dsum
  rw [pot_active_root, Finset.sum_singleton]
  simp [delta, pot_active_root]

end MobilityMatters.Survey.CollaborativeExploration.LayeredTree
