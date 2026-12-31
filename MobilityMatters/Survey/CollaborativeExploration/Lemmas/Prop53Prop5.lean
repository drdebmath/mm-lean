module

public import MobilityMatters.Survey.CollaborativeExploration.Lemmas.Prop53Pot
public import MobilityMatters.Survey.CollaborativeExploration.Lemmas.Prop53Delta

@[expose] public section

/-!
# [Cosson2025Asynchronous] Prop. 5.3: property (5) of the tie-broken argmin

Hub task #3000 piece (Cos25 v2 §5.2 p.12). A tie-broken minimiser `z` of (7) satisfies the strict
form of (8) (`D(z) < OT↑(z, z') + D(z')` for `z' ≠ z`, from the optimality, the triangle inequality of
`OT↑` and the tie-break), hence (5) `z_ℓ ≤ (2 x_ℓ - δ_ℓ)_+` by the mass-shift argument: move a small
mass `ε` from a violating leaf `ℓ` to a leaf `ℓ'` below the first non-violating ancestor `A`, which
lowers `D` by exactly `ε d(ℓ, A) = OT↑(z, z')`. The data layer `L` (of `x` and `δ`) may be a subset of
the decision layer `Lz` (needed for the relaxation (10) of deletions).

| Lean | content | status |
|---|---|---|
| `p5g`, `p5g_split` | `g = z + δ - 2x` is additive over the children in `T(Lz)` off `Lz` | PROVED |
| `p5_descend`, `p5_last_nonpos` | descent to a leaf along `g < 0`; the last prefix with `g ≤ 0` | PROVED |
| `tieMin_le` | (5): `z_ℓ ≤ (2 x_ℓ - δ_ℓ)_+` for every leaf `ℓ ∈ Lz` | PROVED |
-/

namespace MobilityMatters.Survey.CollaborativeExploration.LayeredTree

/-- The summand of the potential: `g_u = z_u + δ_u - 2 x_u`. -/
noncomputable def p5g (Lz : Finset Node) (p : Node → ℝ) (L : Finset Node) (q : Node → ℝ)
    (u : Node) : ℝ :=
  cfg Lz p u + delta L u - 2 * cfg L q u

/-- Monotonicity of the active set: if the data layer `L` is contained in the decision layer `Lz`, every node on a root-to-leaf path of `L` is active for `Lz`, so `T(L) ⊆ T(Lz)`. Used to sum `g` over the children in `T(Lz)`. -/
theorem p5_active_mono {L Lz : Finset Node} (h : L ⊆ Lz) : active L ⊆ active Lz := by
  intro u hu
  obtain ⟨ℓ, hℓ, hp⟩ := pot_mem_active.1 hu
  exact pot_mem_active.2 ⟨ℓ, h hℓ, hp⟩

/-- Off `M`, a configuration on `M` is the sum over the children in any `T(N) ⊇ T(M)`. -/
theorem p5_cfg_split {M N : Finset Node} (hMN : active M ⊆ active N) (r : Node → ℝ) {u : Node}
    (hu : u ∉ M) : cfg M r u = ∑ c ∈ pdC N u, cfg M r c := by
  have hsplit : M.filter (fun ℓ => u <+: ℓ) =
      (pdC N u).biUnion (fun v => M.filter (fun ℓ => v <+: ℓ)) := by
    ext ℓ
    rw [Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨hℓ, hup⟩
      have hne : u ≠ ℓ := fun h => hu (by rw [h]; exact hℓ)
      have hlt : u.length < ℓ.length := by
        rcases Nat.lt_or_ge u.length ℓ.length with h | h
        · exact h
        · exact absurd (hup.eq_of_length (le_antisymm hup.length_le h)) hne
      refine ⟨ℓ.take (u.length + 1), ?_, Finset.mem_filter.2 ⟨hℓ, pd_take_prefix _ ℓ⟩⟩
      refine pd_mem_C.2 ⟨hMN (pot_mem_active.2 ⟨ℓ, hℓ, pd_take_prefix _ ℓ⟩), ?_, ?_⟩
      · rw [List.length_take]
        omega
      · exact List.prefix_of_prefix_length_le hup (pd_take_prefix _ ℓ)
          (by rw [List.length_take]; omega)
    · rintro ⟨v, hv, hvℓ⟩
      rw [Finset.mem_filter] at hvℓ
      exact ⟨hvℓ.1, (pd_mem_C.1 hv).2.2.trans hvℓ.2⟩
  have hdisj : ((pdC N u : Finset Node) : Set Node).PairwiseDisjoint
      (fun v => M.filter (fun ℓ => v <+: ℓ)) := by
    intro v₁ h₁ v₂ h₂ hne
    refine Finset.disjoint_left.2 ?_
    intro ℓ hℓ1 hℓ2
    have a1 := (Finset.mem_filter.1 hℓ1).2
    have a2 := (Finset.mem_filter.1 hℓ2).2
    have l1 := (pd_mem_C.1 (Finset.mem_coe.1 h₁)).2.1
    have l2 := (pd_mem_C.1 (Finset.mem_coe.1 h₂)).2.1
    exact hne ((List.prefix_of_prefix_length_le a1 a2 (by omega)).eq_of_length (by omega))
  show ∑ ℓ ∈ M.filter (fun ℓ => u <+: ℓ), r ℓ = _
  rw [hsplit, Finset.sum_biUnion hdisj]
  rfl

/-- For a layer `L`, `δ` is its own configuration: `δ_u` equals the sum of `δ` over the leaves of `L` below `u`, at every node `u` (both sides vanish off `active L`). Lets `δ` split additively over children, as used in `p5g_split`. -/
theorem p5_delta_eq_cfg {L : Finset Node} (hL : IsLayer L) (u : Node) :
    delta L u = cfg L (delta L) u := by
  by_cases hu : u ∈ active L
  · exact (cfg_delta hL u hu).symm
  · rw [cfg_eq_zero_of_not_mem_active L _ u hu]
    unfold delta
    rw [ite_eq_right hu]

/-- `g` is additive over the children in `T(Lz)` at every node off `Lz`. -/
theorem p5g_split {Lz L : Finset Node} {p q : Node → ℝ} (hL : IsLayer L) (hsub : L ⊆ Lz)
    {u : Node} (hu : u ∉ Lz) : p5g Lz p L q u = ∑ c ∈ pdC Lz u, p5g Lz p L q c := by
  have hmono := p5_active_mono hsub
  have huL : u ∉ L := fun h => hu (hsub h)
  have e1 := p5_cfg_split (M := Lz) (N := Lz) (Finset.Subset.refl _) p hu
  have e2 := p5_cfg_split hmono q huL
  have e3 : delta L u = ∑ c ∈ pdC Lz u, delta L c := by
    rw [p5_delta_eq_cfg hL u, p5_cfg_split hmono (delta L) huL]
    exact Finset.sum_congr rfl (fun c _ => (p5_delta_eq_cfg hL c).symm)
  unfold p5g
  rw [e1, e2, e3, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]

/-- From a node with `g < 0`, a descending path with `g < 0` reaches a leaf of `Lz`. -/
theorem p5_descend (g : Node → ℝ) (Lz : Finset Node)
    (hsplit : ∀ u, u ∉ Lz → g u = ∑ c ∈ pdC Lz u, g c) :
    ∀ n : ℕ, ∀ u : Node, Lz.sup List.length - u.length = n → g u < 0 →
      ∃ ℓ' ∈ Lz, u <+: ℓ' ∧ ∀ v, u <+: v → v <+: ℓ' → g v < 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro u hn hgu
  by_cases hu : u ∈ Lz
  · refine ⟨u, hu, List.prefix_refl u, fun v h1 h2 => ?_⟩
    have : v = u := h2.eq_of_length (le_antisymm h2.length_le h1.length_le)
    rw [this]
    exact hgu
  · have hs := hsplit u hu
    obtain ⟨c, hc, hgc⟩ : ∃ c ∈ pdC Lz u, g c < 0 := by
      by_contra hno
      push Not at hno
      have := Finset.sum_nonneg hno
      linarith
    obtain ⟨hca, hcl, hcp⟩ := pd_mem_C.1 hc
    have hle := pd_len_le hca
    obtain ⟨ℓ', hℓ', hcℓ', hall⟩ := ih (Lz.sup List.length - c.length) (by omega) c rfl hgc
    refine ⟨ℓ', hℓ', hcp.trans hcℓ', fun v h1 h2 => ?_⟩
    rcases Nat.lt_or_ge u.length v.length with h | h
    · exact hall v (List.prefix_of_prefix_length_le hcℓ' h2 (by omega)) h2
    · have : v = u := (h1.eq_of_length (le_antisymm h1.length_le h)).symm
      rw [this]
      exact hgu

/-- The last prefix of `ℓ` with `g ≤ 0`, when `g ≤ 0` at the root and `g > 0` at `ℓ`. -/
theorem p5_last_nonpos (g : Node → ℝ) (ℓ : Node) (h0 : g [] ≤ 0) (hl : 0 < g ℓ) :
    ∃ a, a < ℓ.length ∧ g (ℓ.take a) ≤ 0 ∧
      ∀ j, a < j → j ≤ ℓ.length → 0 < g (ℓ.take j) := by
  classical
  let K := (Finset.range (ℓ.length + 1)).filter (fun k => g (ℓ.take k) ≤ 0)
  have h0K : 0 ∈ K := Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.succ_pos _), by simpa using h0⟩
  have hm := Finset.mem_filter.1 (K.max'_mem ⟨0, h0K⟩)
  refine ⟨K.max' ⟨0, h0K⟩, ?_, hm.2, ?_⟩
  · have h1 := Finset.mem_range.1 hm.1
    rcases Nat.lt_or_ge (K.max' ⟨0, h0K⟩) ℓ.length with h | h
    · exact h
    · exfalso
      have heq : K.max' ⟨0, h0K⟩ = ℓ.length := by omega
      have h2 := hm.2
      rw [heq] at h2
      simp only [List.take_length] at h2
      linarith
  · intro j hj hjl
    by_contra hneg
    push Not at hneg
    have hjK : j ∈ K := Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hneg⟩
    have := K.le_max' j hjK
    omega

/-- Elementary real inequality `max A 0 + max B 0 ≤ max C 0` under any of three sign cases (`A, B ≥ 0` with `A + B ≤ C`; `A, B ≤ 0`; `A ≤ 0` with `B ≤ C`). Used termwise to show the mass shift lowers the potential in `tieMin_le`. -/
theorem p5_helper {A B C : ℝ}
    (h : (0 ≤ A ∧ 0 ≤ B ∧ A + B ≤ C) ∨ (A ≤ 0 ∧ B ≤ 0) ∨ (A ≤ 0 ∧ B ≤ C)) :
    max A 0 + max B 0 ≤ max C 0 := by
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [max_eq_left h1, max_eq_left h2]
    exact h3.trans (le_max_left _ _)
  · rw [max_eq_right h1, max_eq_right h2]
    linarith [le_max_right C 0]
  · rw [max_eq_right h1, zero_add]
    exact max_le_max h2 le_rfl

/-- Moving `ε` from the leaf `ℓ` to the leaf `ℓ'` changes the configuration on their two paths. -/
theorem p5_cfg_shift {M : Finset Node} {p p' : Node → ℝ} {ℓ ℓ' : Node} {ε : ℝ} (hℓ : ℓ ∈ M)
    (hℓ' : ℓ' ∈ M)
    (hp' : ∀ v, p' v = p v - (if v = ℓ then ε else 0) + (if v = ℓ' then ε else 0)) (u : Node) :
    cfg M p' u = cfg M p u - (if u <+: ℓ then ε else 0) + (if u <+: ℓ' then ε else 0) := by
  unfold cfg
  simp only [hp']
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_filter, hℓ, hℓ', true_and]

/-- Property (5) of the tie-broken argmin: for a tie-broken minimiser `p` of (7), `p_ℓ ≤ (2 x_ℓ - δ_ℓ)_+` at every leaf `ℓ ∈ Lz`. Proof by contradiction: a violating leaf gives a prefix where `g = p + δ - 2x` turns positive, a descent to a leaf with `g < 0`, and a small mass shift `ε` between the two leaves that strictly lowers the objective by `OT↑`, contradicting optimality and the tie-break. -/
theorem tieMin_le {L0 Lz L : Finset Node} {p0 q p : Node → ℝ} (hLz : IsLayer Lz) (hL : IsLayer L)
    (hne : L.Nonempty) (hsub : L ⊆ Lz) (hq : IsDist L q) (hp : IsTieMin L0 p0 Lz L q p) :
    ∀ ℓ ∈ Lz, p ℓ ≤ max (2 * cfg L q ℓ - delta L ℓ) 0 := by
  classical
  intro ℓ hℓ
  by_contra hcon
  push Not at hcon
  have hpd : IsDistOn Lz p := hp.1.1
  have hpl : 0 < p ℓ := lt_of_le_of_lt (le_max_right _ _) hcon
  have hgl : 0 < p5g Lz p L q ℓ := by
    have := le_max_left (2 * cfg L q ℓ - delta L ℓ) 0
    unfold p5g
    rw [cfg_of_mem_layer hLz p hℓ]
    linarith
  have hroot : p5g Lz p L q [] = 0 := by
    obtain ⟨m, hm⟩ := hne
    have hra : ([] : Node) ∈ active L := pot_mem_active.2 ⟨m, hm, List.nil_prefix⟩
    have hd : delta L [] = 1 := by simp [delta, hra]
    unfold p5g
    rw [cfg_root, cfg_root, hpd.1.2, hq.2, hd]
    norm_num
  obtain ⟨a, hal, hga, hpos⟩ := p5_last_nonpos (p5g Lz p L q) ℓ hroot.le hgl
  have hAlen : (ℓ.take a).length = a := by
    rw [List.length_take]
    omega
  have hAnot : ℓ.take a ∉ Lz := fun h => by
    have h1 := hLz _ h _ hℓ (pd_take_prefix a ℓ)
    have h2 := congrArg List.length h1
    omega
  have hc0 : ℓ.take (a + 1) ∈ pdC Lz (ℓ.take a) :=
    pd_mem_C.2 ⟨pot_mem_active.2 ⟨ℓ, hℓ, pd_take_prefix _ ℓ⟩,
      by rw [List.length_take, hAlen]; omega,
      List.prefix_of_prefix_length_le (pd_take_prefix a ℓ) (pd_take_prefix (a + 1) ℓ)
        (by rw [hAlen, List.length_take]; omega)⟩
  have hgc0 := hpos (a + 1) (by omega) (by omega)
  obtain ⟨c1, hc1, hgc1⟩ : ∃ c ∈ pdC Lz (ℓ.take a), p5g Lz p L q c < 0 := by
    by_contra hno
    push Not at hno
    have hs := p5g_split (p := p) (q := q) hL hsub hAnot
    have := Finset.single_le_sum (f := p5g Lz p L q) (fun c hc => hno c hc) hc0
    linarith
  obtain ⟨-, hc1l, hc1p⟩ := pd_mem_C.1 hc1
  obtain ⟨ℓ', hℓ', hc1ℓ', hdesc⟩ :=
    p5_descend (p5g Lz p L q) Lz (fun u hu => p5g_split hL hsub hu) _ c1 rfl hgc1
  have hAc1 : ℓ.take a <+: ℓ' := hc1p.trans hc1ℓ'
  have hne' : ℓ ≠ ℓ' := by
    rintro rfl
    have hlen : (ℓ.take (a + 1)).length = c1.length := by
      rw [List.length_take, hc1l, hAlen]
      omega
    have : ℓ.take (a + 1) = c1 :=
      (List.prefix_of_prefix_length_le (pd_take_prefix _ ℓ) hc1ℓ' hlen.le).eq_of_length hlen
    rw [this] at hgc0
    linarith
  have hclassA : ∀ u, u <+: ℓ → ¬ u <+: ℓ' → 0 < p5g Lz p L q u := by
    intro u h1 h2
    have hu : u = ℓ.take u.length := List.prefix_iff_eq_take.1 h1
    rcases Nat.lt_or_ge a u.length with h | h
    · rw [hu]
      exact hpos _ h h1.length_le
    · exact absurd ((List.prefix_of_prefix_length_le h1 (pd_take_prefix a ℓ)
        (by rw [hAlen]; exact h)).trans hAc1) h2
  have hclassB : ∀ u, u <+: ℓ' → ¬ u <+: ℓ → p5g Lz p L q u < 0 := by
    intro u h1 h2
    rcases Nat.lt_or_ge a u.length with h | h
    · exact hdesc u (List.prefix_of_prefix_length_le hc1ℓ' h1 (by rw [hc1l, hAlen]; omega)) h1
    · exact absurd ((List.prefix_of_prefix_length_le h1 hAc1
        (by rw [hAlen]; exact h)).trans (pd_take_prefix a ℓ)) h2
  -- the step size
  obtain ⟨m, hm, hmle⟩ : ∃ m : ℝ, 0 < m ∧
      ∀ u ∈ active Lz, p5g Lz p L q u ≠ 0 → m ≤ |p5g Lz p L q u| := by
    let S := (active Lz).filter (fun u => p5g Lz p L q u ≠ 0)
    have hS : S.Nonempty :=
      ⟨ℓ, Finset.mem_filter.2 ⟨pot_mem_active.2 ⟨ℓ, hℓ, List.prefix_refl ℓ⟩, hgl.ne'⟩⟩
    refine ⟨S.inf' hS (fun u => |p5g Lz p L q u|),
      (Finset.lt_inf'_iff hS).2 (fun u hu => abs_pos.2 (Finset.mem_filter.1 hu).2),
      fun u hu h => Finset.inf'_le _ (Finset.mem_filter.2 ⟨hu, h⟩)⟩
  obtain ⟨ε, hε, hεp, hεm⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ p ℓ ∧ ε ≤ m :=
    ⟨min (p ℓ) m, lt_min hpl hm, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨p', hp'⟩ : ∃ p' : Node → ℝ,
      ∀ v, p' v = p v - (if v = ℓ then ε else 0) + (if v = ℓ' then ε else 0) :=
    ⟨_, fun v => rfl⟩
  have hcfg' := p5_cfg_shift (M := Lz) hℓ hℓ' hp'
  have hP' : IsDistOn Lz p' := by
    refine ⟨⟨fun v hv => ?_, ?_⟩, fun v hv => ?_⟩
    · rw [hp']
      by_cases h1 : v = ℓ
      · subst h1
        rw [ite_eq_left rfl, ite_eq_right hne']
        linarith
      · rw [ite_eq_right h1]
        have := hpd.1.1 v hv
        split_ifs <;> linarith
    · rw [← cfg_root Lz p', hcfg', cfg_root, hpd.1.2, ite_eq_left List.nil_prefix,
        ite_eq_left List.nil_prefix]
      ring
    · have h1 : v ≠ ℓ := fun h => hv (by rw [h]; exact hℓ)
      have h2 : v ≠ ℓ' := fun h => hv (by rw [h]; exact hℓ')
      rw [hp', ite_eq_right h1, ite_eq_right h2, hpd.2 v hv]
      ring
  have hU : active Lz ∪ active L = active Lz := Finset.union_eq_left.2 (p5_active_mono hsub)
  have hdrop : OTup Lz p Lz p' + Pot Lz p' L q ≤ Pot Lz p L q := by
    unfold OTup Pot
    rw [hU, Finset.union_self, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun u hu => ?_)
    rw [hcfg' u]
    apply p5_helper
    by_cases h1 : u <+: ℓ <;> by_cases h2 : u <+: ℓ'
    · right; right
      rw [ite_eq_left h1, ite_eq_left h2]
      constructor <;> linarith
    · left
      have hg := hclassA u h1 h2
      have hmu := hmle u hu hg.ne'
      rw [abs_of_pos hg] at hmu
      unfold p5g at hg hmu
      rw [ite_eq_left h1, ite_eq_right h2]
      refine ⟨by linarith, by linarith, by linarith⟩
    · right; left
      have hg := hclassB u h2 h1
      have hmu := hmle u hu hg.ne
      rw [abs_of_neg hg] at hmu
      unfold p5g at hg hmu
      rw [ite_eq_right h1, ite_eq_left h2]
      constructor <;> linarith
    · right; right
      rw [ite_eq_right h1, ite_eq_right h2]
      constructor <;> linarith
  have hOpos : 0 < OTup Lz p Lz p' := by
    have hla : ℓ ∈ active Lz := pot_mem_active.2 ⟨ℓ, hℓ, List.prefix_refl ℓ⟩
    have hn : ¬ ℓ <+: ℓ' := fun h => hne' (hLz ℓ hℓ ℓ' hℓ' h)
    have hterm : max (cfg Lz p ℓ - cfg Lz p' ℓ) 0 = ε := by
      rw [hcfg', ite_eq_left (List.prefix_refl ℓ), ite_eq_right hn, max_eq_left]
      · ring
      · linarith
    unfold OTup
    rw [Finset.union_self]
    calc 0 < ε := hε
      _ = max (cfg Lz p ℓ - cfg Lz p' ℓ) 0 := hterm.symm
      _ ≤ _ := Finset.single_le_sum (f := fun u => max (cfg Lz p u - cfg Lz p' u) 0)
          (fun u _ => le_max_right _ _) hla
  have hle := hp.1.2 p' hP'
  have htri := OTup_triangle L0 Lz Lz p0 p p'
  unfold Obj at hle
  have hargmin : IsArgmin L0 p0 Lz L q p' := ⟨hP', fun p'' hp'' => by
    have := hp.1.2 p'' hp''
    unfold Obj at this ⊢
    linarith⟩
  have htie := hp.2 p' hargmin
  linarith

end MobilityMatters.Survey.CollaborativeExploration.LayeredTree
