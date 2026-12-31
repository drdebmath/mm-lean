module

public import MobilityMatters.Survey.CollaborativeExploration.Lemmas.Prop53Defs

@[expose] public section

/-!
# [Cosson2025Asynchronous] Prop. 5.3: `L ≤ 1 + w L_z`

Hub task #2996 piece. Cos25 v2 p.11 and footnote 11: on an elementary instance that forks only leaves of
positive `z`-mass, every node but the root is a child of a forked leaf, each leaf is forked at most once
and gets at most `w` children.

| Lean | content | status |
|---|---|---|
| `length_le_of_forksPositive` | `L ≤ 1 + w · |support z|` | PROVED |
-/

namespace MobilityMatters.Survey.CollaborativeExploration.LayeredTree

/-- The nodes of the layers `0, …, t`: `⋃_{s ≤ t} T(L s)`. -/
def upTo (I : Instance) (t : ℕ) : Finset Node :=
  (Finset.range (t + 1)).biUnion fun s => active (I.layer s)

/-- Membership in `active L`: `u` is a node of `active L` iff it is a prefix of some leaf `ℓ ∈ L`. Used in `length_aux`. -/
private theorem mem_active' {L : Finset Node} {u : Node} :
    u ∈ active L ↔ ∃ ℓ ∈ L, u <+: ℓ := by
  simp [active, Finset.mem_biUnion, List.mem_inits]

/-- Membership in `upTo I t`: `u` lies in `active (I.layer s)` for some layer `s ≤ t`. Used by `upTo_succ` and `length_aux`. -/
private theorem mem_upTo {I : Instance} {t : ℕ} {u : Node} :
    u ∈ upTo I t ↔ ∃ s ≤ t, u ∈ active (I.layer s) := by
  simp [upTo, Nat.lt_succ_iff]

/-- Layers `0, …, t+1` are layers `0, …, t` together with the nodes of layer `t+1`: `upTo I (t+1) = upTo I t ∪ active (I.layer (t+1))`. Rewritten with `rw [upTo_succ]` in the inductive step of `length_aux`. -/
private theorem upTo_succ (I : Instance) (t : ℕ) :
    upTo I (t + 1) = upTo I t ∪ active (I.layer (t + 1)) := by
  ext u
  simp only [Finset.mem_union, mem_upTo]
  constructor
  · rintro ⟨s, hs, hu⟩
    rcases Nat.lt_or_ge s (t + 1) with h | h
    · exact Or.inl ⟨s, by omega, hu⟩
    · exact Or.inr (by rwa [show s = t + 1 by omega] at hu)
  · rintro (⟨s, hs, hu⟩ | hu)
    · exact ⟨s, by omega, hu⟩
    · exact ⟨t + 1, le_rfl, hu⟩

/-- The counting invariant: up to time `t` the nodes number at most `1 + w |C|` for a set `C` of
positive-mass forked leaves, none of which lies below a leaf of the current layer. -/
private theorem length_aux (w : ℕ) (z : FracAlg) (J : Instance) (hJ : J.Elementary)
    (hw : J.WidthLe w) (hpos : z.ForksPositive J) :
    ∀ t ≤ J.len, ∃ C : Finset Node, C ⊆ z.support J ∧
      (∀ c ∈ C, ∀ ℓ ∈ J.layer t, ¬ ℓ <+: c) ∧ (upTo J t).card ≤ 1 + w * C.card := by
  intro t
  induction t with
  | zero =>
    intro _
    refine ⟨∅, by simp, by simp, ?_⟩
    have : upTo J 0 = {[]} := by
      ext u; simp [upTo, active, J.layer_zero]
    simp [this]
  | succ t ih =>
    intro ht
    obtain ⟨C, hCs, hCl, hcard⟩ := ih (by omega)
    have htl : t < J.len := by omega
    have hLt := J.isLayer t (by omega)
    rw [upTo_succ]
    rcases hJ t htl with hsub | ⟨F, hFL, hFne, _hkeep, hchild, hnew⟩
    · refine ⟨C, hCs, fun c hc ℓ hℓ => hCl c hc ℓ (hsub hℓ), ?_⟩
      have : active (J.layer (t + 1)) ⊆ upTo J t := by
        intro u hu
        obtain ⟨ℓ, hℓ, hu⟩ := mem_active'.1 hu
        exact mem_upTo.2 ⟨t, le_rfl, mem_active'.2 ⟨ℓ, hsub hℓ, hu⟩⟩
      rw [Finset.union_eq_left.2 this]
      exact hcard
    · have hFnot : ∀ f ∈ F, ∀ v ∈ J.layer (t + 1), ¬ v <+: f := by
        intro f hfF v hv hvf
        rcases hnew v hv with hv' | ⟨ℓ, hℓ, i, rfl⟩
        · have := hLt v (Finset.mem_sdiff.1 hv').1 f (hFL hfF) hvf
          exact (Finset.mem_sdiff.1 hv').2 (this ▸ hfF)
        · have hpre : ℓ <+: f := (List.prefix_append ℓ [i]).trans hvf
          have := hLt ℓ (hFL hℓ) f (hFL hfF) hpre
          subst this
          have := hvf.length_le
          simp at this
      have hdisj : Disjoint C F := by
        rw [Finset.disjoint_left]
        intro c hc hcF
        exact hCl c hc c (hFL hcF) (List.prefix_refl c)
      refine ⟨C ∪ F, ?_, ?_, ?_⟩
      · intro f hf
        rcases Finset.mem_union.1 hf with hf | hfF
        · exact hCs hf
        · unfold FracAlg.support
          rw [Finset.mem_filter]
          refine ⟨?_, t, by omega, ?_⟩
          · unfold Instance.nodes
            rw [Finset.mem_biUnion]
            exact ⟨t, Finset.mem_range.2 (by omega),
              mem_active'.2 ⟨f, hFL hfF, List.prefix_refl f⟩⟩
          · rw [cfg_of_mem_layer hLt _ (hFL hfF)]
            obtain ⟨i, hi⟩ := hchild f hfF
            exact hpos t htl f (hFL hfF) (fun hmem => hFnot f hfF f hmem (List.prefix_refl f))
              ⟨f ++ [i], hi, List.prefix_append f [i]⟩
      · intro c hc ℓ hℓ hpre
        rcases Finset.mem_union.1 hc with hc | hc
        · rcases hnew ℓ hℓ with hℓ' | ⟨m, hm, i, rfl⟩
          · exact hCl c hc ℓ (Finset.mem_sdiff.1 hℓ').1 hpre
          · exact hCl c hc m (hFL hm) ((List.prefix_append m [i]).trans hpre)
        · exact hFnot c hc ℓ hℓ hpre
      · have hsub : active (J.layer (t + 1)) ⊆ upTo J t ∪ J.layer (t + 1) := by
          intro u hu
          obtain ⟨v, hv, huv⟩ := mem_active'.1 hu
          rcases hnew v hv with hv' | ⟨m, hm, i, rfl⟩
          · exact Finset.mem_union_left _ (mem_upTo.2 ⟨t, le_rfl,
              mem_active'.2 ⟨v, (Finset.mem_sdiff.1 hv').1, huv⟩⟩)
          · rcases List.prefix_concat_iff.1 huv with h | h
            · exact Finset.mem_union_right _ (h ▸ hv)
            · exact Finset.mem_union_left _ (mem_upTo.2 ⟨t, le_rfl,
                mem_active'.2 ⟨m, hFL hm, h⟩⟩)
        have h1 : (upTo J t ∪ active (J.layer (t + 1))).card ≤ (upTo J t).card + w :=
          calc _ ≤ (upTo J t ∪ J.layer (t + 1)).card :=
                Finset.card_le_card (Finset.union_subset Finset.subset_union_left hsub)
            _ ≤ (upTo J t).card + (J.layer (t + 1)).card := Finset.card_union_le _ _
            _ ≤ _ := by have := hw (t + 1) ht; omega
        have h2 : (C ∪ F).card = C.card + F.card := Finset.card_union_of_disjoint hdisj
        have h3 : 1 ≤ F.card := Finset.card_pos.2 hFne
        rw [h2, Nat.mul_add]
        have := Nat.mul_le_mul_left w h3
        omega

/-- Prop. 5.3 of Cosson2025Asynchronous: if `J` is elementary, has width at most `w` and forks only leaves of positive `z`-mass, then its length is at most `1 + w · |support z|`. Applies `length_aux` at the last layer `J.len`. Used in `Prop53.lean` (`length_le_of_forksPositive w zE J hJe hJw hJf`). -/
theorem length_le_of_forksPositive (w : ℕ) (z : FracAlg) (J : Instance) (hJ : J.Elementary)
    (hw : J.WidthLe w) (hf : z.ForksPositive J) :
    (J.length : ℝ) ≤ 1 + w * (z.support J).card := by
  obtain ⟨C, hCs, -, hcard⟩ := length_aux w z J hJ hw hf J.len le_rfl
  have hn : J.length ≤ 1 + w * (z.support J).card := by
    have h1 : J.length = (upTo J J.len).card := rfl
    have := Nat.mul_le_mul_left w (Finset.card_le_card hCs)
    omega
  exact_mod_cast hn

end MobilityMatters.Survey.CollaborativeExploration.LayeredTree
