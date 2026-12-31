module

public import MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAHRun
public import MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAHCrossL1
public import MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAHBigEquiv
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.CardLeTwoPowFree

@[expose] public section

/-!
# Algorithm `A_H`: at `b ≥ 4`, while `b` stays, `Q_b` stays not full and `L1` stays nonempty

Source: [Cicerone2025Gathering] §5.3, property H3 of Lemmas 3–10, pp. 13–17 (a move of Tasks
T2–T7 never creates the fully occupied `Q_b`) and Table 1, p. 13 (no transition from T2–T5 to
T6/T7/T8).  Task T7 (Lemma 10) never applies in this formalisation (`coreBig_of_not_L1` in
`HypercubeAHNoT7.lean`: with `L1 = ∅` and `Q_b` not full the moves are those of T6), so H3 is
needed only for the moves of Lemmas 3–9 (T2–T6).
Subtask of #1189 (`HypercubeAHDescent.descent_nonfull`); shared by its phase lemmas.

| Source | Lean name | Status |
| --- | --- | --- |
| H3 of Lemmas 3–9 (T2–T6; T7 never applies) | `nonfull_step` | PROVED |
| Table 1: T2–T5 never lead to T6–T8 | `L1_step` | PROVED |
| both, along a run until `b` drops | `stay_or_drop` | PROVED |

Proof.  Counting in `Q_b` (`si_card_le_two_pow_free`): one side of a cut holds at most
`half = 2^(b-1)` nodes, a quarter at most `2^(b-2)`, and the `D`-side of a cut has at least
`half` nodes of `Q_b` (`si_dhalf`).  Hence a cut with `oS ≤ 2` and `oD ≥ half - 1` is in `L1`
when `b ≥ 4` (`si_lopsided`), and a set with a cut of `S`-side `< half` does not fill `Q_b`
(`si_card_lt`).  Every move of T2–T5 either crosses a cut of `L1` from its `S`-side
(T2/T3/T4: `crossed_L1_stays`) or leaves such a lopsided cut (T5.a/b/c, `si_big_post`); T6
(`L1 = ∅`) starts from a set split evenly by every cut, so one more node does not fill `Q_b`.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAH

/-! ## Counting in the bounding sub-cube -/

/-- A set of nodes has at most `2 ^ b` nodes (copy of `HypercubeAHPhaseB.card_le_two_pow_free`,
which imports this file). -/
theorem si_card_le_two_pow_free {d : ℕ} (S : Finset (W d)) : S.card ≤ 2 ^ (free S).card :=
  Shared.card_le_two_pow_free S

/-- The free coordinates are monotone: a subset `A ⊆ T` has no free coordinate that `T` lacks,
so its bounding sub-cube lies in that of `T`. -/
theorem si_free_sub {d : ℕ} {T A : Finset (W d)} (hA : A ⊆ T) : free A ⊆ free T := by
  intro i hi
  simp only [free, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  obtain ⟨u, hu, v, hv, h⟩ := hi
  exact ⟨u, hA hu, v, hA hv, h⟩

/-- A coordinate on which every node of `A` takes the same value `c` is not free in `A`. -/
theorem si_not_free {d : ℕ} {A : Finset (W d)} {i : Fin d} {c : Bool}
    (h : ∀ v ∈ A, v i = c) : i ∉ free A := by
  intro hi
  simp only [free, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  obtain ⟨u, hu, v, hv, huv⟩ := hi
  exact huv (by rw [h u hu, h v hv])

/-- On `Bool`, `a ≠ b` means `a = !b` (used to name the other side of a cut). -/
theorem si_ne_not {a b : Bool} (h : a ≠ b) : a = !b := by
  revert h; cases a <;> cases b <;> simp

/-- One side of a cut of a free coordinate holds at most `2 ^ (b - 1)` nodes. -/
theorem si_side_le {d : ℕ} {T : Finset (W d)} {i : Fin d} (hi : i ∈ free T) (P : W d → Prop)
    [DecidablePred P] (c : Bool) (hP : ∀ v, P v → v i = c) :
    (T.filter P).card ≤ 2 ^ ((free T).card - 1) := by
  have h1 := si_card_le_two_pow_free (T.filter P)
  have h2 : free (T.filter P) ⊆ (free T).erase i := by
    intro k hk
    refine Finset.mem_erase.2 ⟨?_, si_free_sub (Finset.filter_subset _ _) hk⟩
    rintro rfl
    exact si_not_free (A := T.filter P) (c := c) (fun v hv => hP v (Finset.mem_filter.1 hv).2) hk
  have h3 := Finset.card_le_card h2
  rw [Finset.card_erase_of_mem hi] at h3
  exact h1.trans (Nat.pow_le_pow_right (by norm_num) h3)

/-- A quarter of `Q_b` (two free coordinates fixed) holds at most `2 ^ (b - 2)` nodes. -/
theorem si_quarter_le {d : ℕ} {T : Finset (W d)} {i i' : Fin d} (hii : i ≠ i')
    (hi : i ∈ free T) (hi' : i' ∈ free T) (P : W d → Prop) [DecidablePred P] (c c' : Bool)
    (hP : ∀ v, P v → v i = c ∧ v i' = c') :
    (T.filter P).card ≤ 2 ^ ((free T).card - 2) := by
  have h1 := si_card_le_two_pow_free (T.filter P)
  have h2 : free (T.filter P) ⊆ ((free T).erase i).erase i' := by
    intro k hk
    have hk' := si_free_sub (Finset.filter_subset _ _) hk
    refine Finset.mem_erase.2 ⟨?_, Finset.mem_erase.2 ⟨?_, hk'⟩⟩
    · rintro rfl
      exact si_not_free (A := T.filter P) (c := c')
        (fun v hv => (hP v (Finset.mem_filter.1 hv).2).2) hk
    · rintro rfl
      exact si_not_free (A := T.filter P) (c := c)
        (fun v hv => (hP v (Finset.mem_filter.1 hv).2).1) hk
  have h3 := Finset.card_le_card h2
  rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨Ne.symm hii, hi'⟩),
    Finset.card_erase_of_mem hi] at h3
  exact h1.trans (Nat.pow_le_pow_right (by norm_num) (by omega))

/-- With `b = |free T| ≥ 1`, `half T = 2 ^ (b - 1)`: the division in `half` is exact. -/
theorem si_half {d : ℕ} {T : Finset (W d)} (h : 1 ≤ (free T).card) :
    half T = 2 ^ ((free T).card - 1) := by
  unfold half
  obtain ⟨m, hm⟩ : ∃ m, (free T).card = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h).symm⟩
  rw [hm, pow_succ, Nat.mul_div_cancel _ (by norm_num)]
  simp

/-- The `S`-side of a cut `(i, s)` of a free coordinate holds at most `half` occupied nodes. -/
theorem si_oS_le {d : ℕ} {T : Finset (W d)} {i : Fin d} (hi : i ∈ free T) (s : Bool) :
    oS T (i, s) ≤ half T := by
  rw [si_half (Finset.card_pos.2 ⟨i, hi⟩)]
  unfold oS
  exact si_side_le hi _ s (fun v hv => hv)

/-- The `D`-side of a cut `(i, s)` of a free coordinate holds at most `half` occupied nodes
(it is the `S`-side of the cut `(i, !s)`, `oS_eq_oD_not`). -/
theorem si_oD_le {d : ℕ} {T : Finset (W d)} {i : Fin d} (hi : i ∈ free T) (s : Bool) :
    oD T (i, s) ≤ half T := by
  have e := oS_eq_oD_not T i (!s)
  rw [Bool.not_not] at e
  rw [← e]
  exact si_oS_le hi _

/-- Arithmetic: `2 ^ b = 2 * 2 ^ (b - 1)` for `b ≥ 1`. -/
theorem si_two_pow {b : ℕ} (h : 1 ≤ b) : 2 ^ b = 2 * 2 ^ (b - 1) := by
  rw [← pow_succ']; congr 1; omega

/-- A set with a cut whose `S`-side has fewer than `half` nodes does not fill `Q_b`. -/
theorem si_card_lt {d : ℕ} {T : Finset (W d)} {i : Fin d} {s : Bool} (hi : i ∈ free T)
    (h : oS T (i, s) < half T) : T.card < 2 ^ (free T).card := by
  have hb := Finset.card_pos.2 ⟨i, hi⟩
  have h1 := oS_add_oD T (i, s)
  have h2 := si_oD_le hi s
  have h3 := si_half (T := T) hb
  have h4 := si_two_pow hb
  omega

/-- **A lopsided cut is in `L1`**: at `b ≥ 4`, a cut with at most two nodes on its `S`-side
and at least `half - 1` on its `D`-side. -/
theorem si_lopsided {d : ℕ} {T : Finset (W d)} {i : Fin d} {s : Bool}
    (h4 : 4 ≤ (free T).card) (hi : i ∈ free T)
    (hS : oS T (i, s) ≤ 2) (hD : half T ≤ oD T (i, s) + 1) : (i, s) ∈ L1 T := by
  have hhalf := si_half (T := T) (by omega)
  have hq : 2 ^ ((free T).card - 1) = 2 * 2 ^ ((free T).card - 2) := by
    rw [← pow_succ']; congr 1; omega
  have hq4 : 4 ≤ 2 ^ ((free T).card - 2) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hle : ∀ pr ∈ pairs T, oD T pr ≤ oD T (i, s) := by
    rintro ⟨i', s'⟩ hpr
    have hi' : i' ∈ free T := mem_pairs.1 hpr
    by_cases hii : i' = i
    · subst hii
      by_cases hss : s' = s
      · subst hss; exact le_rfl
      · have hs' : s' = !s := si_ne_not hss
        subst hs'
        rw [← oS_eq_oD_not]; omega
    · have hsplit : ((T.filter (fun v => v i' ≠ s')).filter (fun v => v i = s)).card +
          ((T.filter (fun v => v i' ≠ s')).filter (fun v => ¬ v i = s)).card =
          (T.filter (fun v => v i' ≠ s')).card :=
        Finset.card_filter_add_card_filter_not _
      have ha : ((T.filter (fun v => v i' ≠ s')).filter (fun v => v i = s)).card ≤
          oS T (i, s) := by
        unfold oS
        apply Finset.card_le_card
        intro v hv
        simp only [Finset.mem_filter] at hv ⊢
        exact ⟨hv.1.1, hv.2⟩
      have hb : ((T.filter (fun v => v i' ≠ s')).filter (fun v => ¬ v i = s)).card ≤
          2 ^ ((free T).card - 2) := by
        rw [Finset.filter_filter]
        exact si_quarter_le (Ne.symm hii) hi hi' _ (!s) (!s')
          (fun v hv => ⟨si_ne_not hv.2, si_ne_not hv.1⟩)
      have e : oD T (i', s') = (T.filter (fun v => v i' ≠ s')).card := rfl
      omega
  have hmx : mx T = oD T (i, s) :=
    le_antisymm (Finset.sup_le hle) (oD_le_mx (mem_pairs.2 hi))
  refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨mem_pairs.2 hi, hmx.symm⟩, ?_⟩
  show oS T (i, s) < oD T (i, s)
  omega

/-- **The `D`-side of a cut has `half` nodes of `Q_b`**: occupied or in `dEmpty`. -/
theorem si_dhalf {d : ℕ} {S : Finset (W d)} {i : Fin d} {s : Bool} (hne : S.Nonempty)
    (hi : i ∈ free S) : half S ≤ oD S (i, s) + (dEmpty S (i, s)).card := by
  obtain ⟨u, hu⟩ := hne
  obtain ⟨w, hwi, hwk⟩ : ∃ w : W d, w i ≠ s ∧ ∀ k, k ≠ i → w k = u k := by
    by_cases h : u i = s
    · exact ⟨flip u i, by rw [flip_apply_self, h]; cases s <;> simp,
        fun k hk => flip_apply_ne _ hk⟩
    · exact ⟨u, h, fun _ _ => rfl⟩
  have hsub : ((free S).erase i).powerset.image (flipAll w) ⊆
      S.filter (fun v => v i ≠ s) ∪ dEmpty S (i, s) := by
    intro x hx
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 hx
    have hA' := Finset.mem_powerset.1 hA
    have hiA : i ∉ A := fun h => (Finset.mem_erase.1 (hA' h)).1 rfl
    have hxi : flipAll w A i ≠ s := by
      have : flipAll w A i = w i := by simp [flipAll, hiA]
      rw [this]; exact hwi
    have hQ : inQb S (flipAll w A) := by
      intro k hk v hv
      have hkA : k ∉ A := fun h => hk (Finset.mem_erase.1 (hA' h)).2
      have hki : k ≠ i := fun h => hk (h ▸ hi)
      have : flipAll w A k = w k := by simp [flipAll, hkA]
      rw [this, hwk k hki]
      by_contra hne'
      exact hk (by
        simp only [free, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨u, hu, v, hv, hne'⟩)
    by_cases hxS : flipAll w A ∈ S
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hxS, hxi⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, hQ, hxi, hxS⟩)
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (flipAll_injective w), Finset.card_powerset,
    Finset.card_erase_of_mem hi] at h1
  have h2 := Finset.card_union_le (S.filter (fun v => v i ≠ s)) (dEmpty S (i, s))
  have e : oD S (i, s) = (S.filter (fun v => v i ≠ s)).card := rfl
  rw [si_half (Finset.card_pos.2 ⟨i, hi⟩)]
  omega

/-! ## One move: the two sides of a cut -/

/-- After one move of a robot from `p` to `q` (the occupied set becomes `insert q S`, if `p` keeps
a robot, or `insert q (S.erase p)`), the new set lies in `insert q S`. -/
theorem si_sub_insert {d : ℕ} {S S' : Finset (W d)} {p q : W d}
    (hS' : S' = insert q S ∨ S' = insert q (S.erase p)) : S' ⊆ insert q S := by
  rcases hS' with rfl | rfl
  · exact Finset.Subset.refl _
  · exact Finset.insert_subset_insert _ (Finset.erase_subset _ _)

/-- After one move of a robot from `p` to `q`, every occupied node other than `p` is still
occupied: `S.erase p ⊆ S'`. -/
theorem si_erase_sub {d : ℕ} {S S' : Finset (W d)} {p q : W d}
    (hS' : S' = insert q S ∨ S' = insert q (S.erase p)) : S.erase p ⊆ S' := by
  rcases hS' with rfl | rfl
  · exact (Finset.erase_subset _ _).trans (Finset.subset_insert _ _)
  · exact Finset.subset_insert _ _

/-- One move adds at most one occupied node to the `S`-side of any cut. -/
theorem si_oS_step_le {d : ℕ} {S S' : Finset (W d)} {p q : W d}
    (hS' : S' = insert q S ∨ S' = insert q (S.erase p))
    (pr : Fin d × Bool) : oS S' pr ≤ oS S pr + 1 := by
  unfold oS
  calc (S'.filter (fun v => v pr.1 = pr.2)).card
      ≤ ((insert q S).filter (fun v => v pr.1 = pr.2)).card :=
        Finset.card_le_card (Finset.filter_subset_filter _ (si_sub_insert hS'))
    _ ≤ (insert q (S.filter (fun v => v pr.1 = pr.2))).card := by
        apply Finset.card_le_card
        intro v hv
        simp only [Finset.mem_filter, Finset.mem_insert] at hv ⊢
        tauto
    _ ≤ _ := Finset.card_insert_le _ _

/-- One move removes at most one occupied node (the node `p` left) from the `D`-side of any cut. -/
theorem si_oD_step_ge {d : ℕ} {S S' : Finset (W d)} {p q : W d}
    (hS' : S' = insert q S ∨ S' = insert q (S.erase p))
    (pr : Fin d × Bool) : oD S pr ≤ oD S' pr + 1 := by
  unfold oD
  have h1 := Finset.pred_card_le_card_erase (s := S.filter (fun v => v pr.1 ≠ pr.2)) (a := p)
  rw [← Finset.filter_erase] at h1
  have h2 := Finset.card_le_card
    (Finset.filter_subset_filter (fun v => v pr.1 ≠ pr.2) (si_erase_sub hS'))
  omega

/-- A move from a node `p` on the `S`-side of a cut does not shrink its `D`-side. -/
theorem si_oD_mono {d : ℕ} {S S' : Finset (W d)} {p q : W d}
    (hS' : S' = insert q S ∨ S' = insert q (S.erase p)) {pr : Fin d × Bool}
    (hps : p pr.1 = pr.2) : oD S pr ≤ oD S' pr := by
  unfold oD
  apply Finset.card_le_card
  intro v hv
  obtain ⟨hvS, hvi⟩ := Finset.mem_filter.1 hv
  refine Finset.mem_filter.2 ⟨si_erase_sub hS' (Finset.mem_erase.2 ⟨fun e => hvi ?_, hvS⟩), hvi⟩
  rw [e]; exact hps

/-- A move whose destination `q` is on the `D`-side of a cut does not grow its `S`-side. -/
theorem si_oS_anti_cross {d : ℕ} {S S' : Finset (W d)} {p q : W d}
    (hS' : S' = insert q S ∨ S' = insert q (S.erase p))
    {pr : Fin d × Bool} (hq : q pr.1 ≠ pr.2) : oS S' pr ≤ oS S pr := by
  unfold oS
  apply Finset.card_le_card
  intro v hv
  obtain ⟨hvS', hvi⟩ := Finset.mem_filter.1 hv
  rcases Finset.mem_insert.1 (si_sub_insert hS' hvS') with e | e
  · exact absurd (by rw [← e]; exact hvi) hq
  · exact Finset.mem_filter.2 ⟨e, hvi⟩

/-- A move onto an already occupied node `q` does not grow the `S`-side of any cut. -/
theorem si_oS_anti_mem {d : ℕ} {S S' : Finset (W d)} {p q : W d}
    (hS' : S' = insert q S ∨ S' = insert q (S.erase p))
    {pr : Fin d × Bool} (hq : q ∈ S) : oS S' pr ≤ oS S pr := by
  unfold oS
  apply Finset.card_le_card
  apply Finset.filter_subset_filter
  have := si_sub_insert hS'
  rwa [Finset.insert_eq_of_mem hq] at this

/-! ## The moves of T2–T5 -/

/-- **The moves of T2–T5** (`L1 ≠ ∅`, a robot at `p` flips `j ∈ coreBig S p`): either it crosses
a cut `(j, s)` of `L1` from its `S`-side (T2–T4), or the result has a lopsided cut of a free
coordinate of `S`: at most two occupied nodes on its `S`-side and at least `half - 1` on its
`D`-side (T5.a/b/c, the latter two by `si_dhalf`). -/
theorem si_big_post {d : ℕ} {S S' : Finset (W d)} {p : W d} {j : Fin d}
    (hp : p ∈ S) (hL1 : (L1 S).Nonempty) (hj : j ∈ coreBig S p)
    (hS' : S' = insert (flip p j) S ∨ S' = insert (flip p j) (S.erase p)) :
    (∃ s, (j, s) ∈ L1 S ∧ p j = s) ∨
      (∃ i s, i ∈ free S ∧ oS S' (i, s) ≤ 2 ∧ half S ≤ oD S' (i, s) + 1) := by
  have hne : S.Nonempty := ⟨p, hp⟩
  unfold coreBig at hj
  simp only [hL1, ↓reduceIte] at hj
  split_ifs at hj with h2 h21 h3 hA hB
  all_goals simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  · obtain ⟨s, hs, hps⟩ := hj
    exact Or.inl ⟨s, (Finset.mem_filter.1 hs).1, hps⟩
  · obtain ⟨s, hs, hps, -⟩ := hj
    exact Or.inl ⟨s, (Finset.mem_filter.1 (Finset.mem_filter.1 hs).1).1, hps⟩
  · obtain ⟨s, hs, hps, -⟩ := hj
    exact Or.inl ⟨s, (Finset.mem_filter.1 hs).1, hps⟩
  · -- T5.a
    obtain ⟨s, ⟨hs, hfa⟩, -⟩ := hj
    obtain ⟨hfa1, hfa2⟩ := hfa
    have h1 := si_oS_step_le hS' (j, s)
    have h2 := si_oD_step_ge hS' (j, s)
    exact Or.inr ⟨j, s, mem_pairs.1 (L1_sub_pairs hs), by omega, by omega⟩
  · -- T5.b
    obtain ⟨i, s, ⟨hs, hfb⟩, hps, -, -⟩ := hj
    have hi := mem_pairs.1 (L1_sub_pairs hs)
    have h1 := si_oS_step_le hS' (i, s)
    have h2 := si_oD_mono hS' (pr := (i, s)) hps
    have h3 := si_dhalf (s := s) hne hi
    have hb1 := hfb.1
    have hb2 := hfb.2.1
    exact Or.inr ⟨i, s, hi, by omega, by omega⟩
  · -- T5.c
    obtain ⟨i, s, ⟨hs, hfc⟩, w, hw, hpw, v₂, hv₂, -, -, hfl⟩ := hj
    have hi := mem_pairs.1 (L1_sub_pairs hs)
    have hwi : w i ≠ s := (Finset.mem_filter.1 hw).2.2.1
    have hps : p i = s := by
      rw [hpw, flip_apply_self]; revert hwi; cases w i <;> cases s <;> simp
    have h1 := si_oS_anti_mem hS' (pr := (i, s)) (hfl ▸ hv₂)
    have h2 := si_oD_mono hS' (pr := (i, s)) hps
    have h3 := si_dhalf (s := s) hne hi
    have hc1 := hfc.1
    have hc2 := hfc.2.2.1
    exact Or.inr ⟨i, s, hi, by omega, by omega⟩

/-- **T6** (`L1 = ∅`, `Q_b` not full, `b` unchanged): every cut splits `S` evenly, and the move
crosses a cut from its `S`-side, which therefore does not grow; so `Q_b` is still not full.  T7
never applies here (`coreBig_of_not_L1`). -/
theorem si_T6_nonfull {d : ℕ} {S S' : Finset (W d)} {p : W d} {j : Fin d}
    (hp : p ∈ S) (hc : S.card < 2 ^ (free S).card) (hL1 : ¬ (L1 S).Nonempty)
    (hj : j ∈ coreBig S p)
    (hS' : S' = insert (flip p j) S ∨ S' = insert (flip p j) (S.erase p))
    (hfree : free S' = free S) : S'.card < 2 ^ (free S').card := by
  rw [coreBig_of_not_L1 ⟨p, hp⟩ hL1 p] at hj
  simp only [hc, ↓reduceIte] at hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  obtain ⟨s, hs0, hps, -⟩ := hj
  have hjf : j ∈ free S := mem_pairs.1 (Finset.mem_filter.1 hs0).1
  have hn1 : ¬ oS S (j, s) < oD S (j, s) := fun h => hL1 ⟨_, Finset.mem_filter.2 ⟨hs0, h⟩⟩
  have hs1 := mem_L0_of_not_L1 hL1 ⟨j, hjf⟩ hjf (!s)
  have hn2 : ¬ oS S (j, !s) < oD S (j, !s) := fun h => hL1 ⟨_, Finset.mem_filter.2 ⟨hs1, h⟩⟩
  have e1 := oS_eq_oD_not S j s
  have e2 := oS_eq_oD_not S j (!s)
  rw [Bool.not_not] at e2
  have hq : oS S' (j, s) ≤ oS S (j, s) :=
    si_oS_anti_cross hS' (by show flip p j j ≠ s; rw [flip_apply_self, hps]; cases s <;> simp)
  have hsum := oS_add_oD S (j, s)
  have hh : half S' = half S := by unfold half; rw [hfree]
  have hb := Finset.card_pos.2 ⟨j, hjf⟩
  have hp2 := si_two_pow hb
  apply si_card_lt (s := s) (by rw [hfree]; exact hjf)
  rw [hh, si_half hb]
  omega

/-- **H3** (Lemmas 3–9): one move of `A_H` at `b ≥ 4` from an occupied set not filling `Q_b`
that keeps `b` does not fill `Q_b`.  A robot that stays changes nothing; otherwise use
`si_big_post` when `L1 ≠ ∅` and `si_T6_nonfull` when `L1 = ∅`. -/
theorem nonfull_step {d : ℕ} {S S' : Finset (W d)} {p q : W d} (h4 : 4 ≤ (free S).card)
    (hp : p ∈ S) (hc : S.card < 2 ^ (free S).card) (hq : q ∈ ahNext S p)
    (hS' : S' = insert q S ∨ S' = insert q (S.erase p)) (hb : (free S').card = (free S).card) :
    S'.card < 2 ^ (free S').card := by
  rcases mem_ahNext hq with ⟨-, rfl⟩ | ⟨j, hj, rfl⟩
  · have : S' = S := by
      rcases hS' with rfl | rfl
      · exact Finset.insert_eq_of_mem hp
      · exact Finset.insert_erase hp
    rw [this]; exact hc
  · have hjf : j ∈ free S := free_of_mem_ahFlips_big (by omega) hp hc hj
    have hfree : free S' = free S :=
      Finset.eq_of_subset_of_card_le (free_step_subset_big hp hjf hS') hb.ge
    have hh : half S' = half S := by unfold half; rw [hfree]
    rw [ahFlips_eq_coreBig h4] at hj
    by_cases hL1 : (L1 S).Nonempty
    · rcases si_big_post hp hL1 hj hS' with ⟨s, hs, hps⟩ | ⟨i, s, hi, hS2, -⟩
      · apply si_card_lt (s := s) (by rw [hfree]; exact hjf)
        have h1 := si_oS_anti_cross hS' (pr := (j, s))
          (by show flip p j j ≠ s; rw [flip_apply_self, hps]; cases s <;> simp)
        have h2 := (Finset.mem_filter.1 hs).2
        have h3 := si_oD_le hjf s
        rw [hh]; omega
      · apply si_card_lt (s := s) (by rw [hfree]; exact hi)
        have hq4 : 8 ≤ 2 ^ ((free S).card - 1) := by
          calc 8 = 2 ^ 3 := by norm_num
            _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [hh, si_half (by omega)]
        omega
    · exact si_T6_nonfull hp hc hL1 hj hS' hfree

/-- **`L1` stays nonempty**: one move at `b ≥ 4` from a set with `L1 ≠ ∅`, not filling `Q_b`,
that keeps `b`, leaves `L1 ≠ ∅`. -/
theorem L1_step {d : ℕ} {S S' : Finset (W d)} {p q : W d} (h4 : 4 ≤ (free S).card)
    (hp : p ∈ S) (hc : S.card < 2 ^ (free S).card) (hL1 : (L1 S).Nonempty) (hq : q ∈ ahNext S p)
    (hS' : S' = insert q S ∨ S' = insert q (S.erase p)) (hb : (free S').card = (free S).card) :
    (L1 S').Nonempty := by
  rcases mem_ahNext hq with ⟨-, rfl⟩ | ⟨j, hj, rfl⟩
  · have : S' = S := by
      rcases hS' with rfl | rfl
      · exact Finset.insert_eq_of_mem hp
      · exact Finset.insert_erase hp
    rw [this]; exact hL1
  · have hjf : j ∈ free S := free_of_mem_ahFlips_big (by omega) hp hc hj
    have hfree : free S' = free S :=
      Finset.eq_of_subset_of_card_le (free_step_subset_big hp hjf hS') hb.ge
    have hh : half S' = half S := by unfold half; rw [hfree]
    rw [ahFlips_eq_coreBig h4] at hj
    rcases si_big_post hp hL1 hj hS' with ⟨s, hs, hps⟩ | ⟨i, s, hi, hS2, hD2⟩
    · exact ⟨_, crossed_L1_stays hs hp hps hS' hfree⟩
    · exact ⟨_, si_lopsided (by rw [hfree]; exact h4) (by rw [hfree]; exact hi) hS2
        (by rw [hh]; exact hD2)⟩

/-- **Along a run**: either `b` has dropped by round `t + u`, or at `t + u` it is unchanged,
`Q_b` is not full, and `L1` is nonempty if it was at `t`. -/
theorem stay_or_drop {d k : ℕ} {pos : ℕ → Fin k → W d} {act : ℕ → Fin k} (hrun : IsRun pos act)
    {t : ℕ} (h4 : 4 ≤ (free (occ (pos t))).card)
    (hc : (occ (pos t)).card < 2 ^ (free (occ (pos t))).card) (u : ℕ) :
    (∃ v, v ≤ u ∧ (free (occ (pos (t + v)))).card < (free (occ (pos t))).card) ∨
      ((free (occ (pos (t + u)))).card = (free (occ (pos t))).card ∧
        (occ (pos (t + u))).card < 2 ^ (free (occ (pos (t + u)))).card ∧
        ((L1 (occ (pos t))).Nonempty → (L1 (occ (pos (t + u)))).Nonempty)) := by
  induction u with
  | zero => exact Or.inr ⟨rfl, hc, id⟩
  | succ u ih =>
    rcases ih with ⟨v, hv, hlt⟩ | ⟨hbu, hcu, hLu⟩
    · exact Or.inl ⟨v, by omega, hlt⟩
    · have hp : pos (t + u) (act (t + u)) ∈ occ (pos (t + u)) := (mem_occ _ _).2 ⟨_, rfl⟩
      have hq := hrun.lands (t + u)
      have hS' := hrun.occ_step (t + u)
      have h4u : 4 ≤ (free (occ (pos (t + u)))).card := by rw [hbu]; exact h4
      have hle := card_free_step_big (by omega) hp hcu hq hS'
      rw [show t + (u + 1) = t + u + 1 by omega]
      by_cases hlt : (free (occ (pos (t + u + 1)))).card < (free (occ (pos t))).card
      · exact Or.inl ⟨u + 1, le_rfl, by rw [show t + (u + 1) = t + u + 1 by omega]; exact hlt⟩
      · have hb' : (free (occ (pos (t + u + 1)))).card = (free (occ (pos (t + u)))).card := by
          omega
        exact Or.inr ⟨by omega, nonfull_step h4u hp hcu hq hS' hb',
          fun h0 => L1_step h4u hp hcu (hLu h0) hq hS' hb'⟩

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAH
