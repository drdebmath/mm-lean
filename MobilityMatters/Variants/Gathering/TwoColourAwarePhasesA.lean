module

public import MobilityMatters.Variants.Gathering.TwoColourAwareMeasure
public import MobilityMatters.Variants.Gathering.TwoColourAwareSegment
public import MobilityMatters.Variants.Gathering.TwoColourAwareRules

@[expose] public section

/-!
# Algorithm 1 under local awareness: the phases AA*A, AA and BB*B of one round

Source: Terai2023Gathering, Lemmas 9, 10 and 12 (PDF pp. 17--19), under the
**local-aware** reading of `TwoColourAwareProgram.lean`.  For each of the three
phases "all A with three or more positions" (`AllA3`, Lemma 9), "AA"
(`PhaseAA`, Lemma 10) and "all B" (`AllB`, Lemma 12) this file proves the five
facts that the fairness argument (`fair_measure_reaches_goal`) consumes: the
invariant `Inv` is kept by one round `IsAwareStep`, the measure `measure` does
not increase, a witness robot exists outside the goal, a witness is kept by a
round that leaves the measure unchanged, and the activation of a witness makes
the measure drop.

| Source item | Lean declaration | Status |
|---|---|---|
| the measure components are monotone in the pending distances | `α_cnt_le_of_pending_le`, `α_total_le_of_pending_le`, `α_cnt_lt_of_pending`, `α_floor_total_lt_of_pending` | PROVED |
| the pending distance in each phase | `α_pending_allA3`, `α_pending_AA`, `α_pending_allB` | PROVED |
| the witness in each phase | `α_witness_allA3`, `α_witness_AA`, `α_witness_allB` | PROVED |
| Lemma 10 (2): a round in which every robot leaves both ends shrinks `dis` by `2δ` | `α_far_round` | PROVED |
| Lemma 9: all A, three or more positions (`AllA3`) | `inv_step_allA3`, `measure_le_allA3`, `witness_exists_allA3`, `witness_stable_allA3`, `witness_progress_allA3` | PROVED |
| Lemma 10: AA (`PhaseAA`) | `inv_step_AA`, `measure_le_AA`, `witness_exists_AA`, `witness_stable_AA`, `witness_progress_AA` | PROVED |
| Lemma 12: all B (`AllB`) | `inv_step_allB`, `measure_le_allB`, `witness_exists_allB`, `witness_stable_allB`, `witness_progress_allB` | PROVED |
-/

namespace MobilityMatters.Variants.Gathering.TwoColourProgram

open Classical MobilityMatters MobilityMatters.Plane

variable {n : ℕ} [NeZero n]

/-! ## General facts about the measure components -/

omit [NeZero n] in
/-- The pending distance is nonnegative (it is a distance, a minimum of distances, or `0`). -/
theorem α_pending_nonneg (cfg : Config n) (i : Fin n) : 0 ≤ pending cfg i := by
  unfold pending
  split_ifs
  · exact le_min dist_nonneg dist_nonneg
  · exact le_rfl
  · exact le_rfl
  · exact dist_nonneg
  · exact le_rfl
  · exact dist_nonneg

omit [NeZero n] in
/-- A support is empty exactly when no robot has that colour. -/
theorem α_support_eq_empty_iff (cfg : Config n) (c : Fin 2) :
    support cfg c = ∅ ↔ ∀ i, (cfg i).2 ≠ c := by
  rw [Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro h i hi
    exact h _ ((mem_support_iff cfg c _).mpr ⟨i, hi, rfl⟩)
  · intro h x hx
    obtain ⟨j, hj, -⟩ := (mem_support_iff cfg c x).mp hx
    exact h j hj

omit [NeZero n] in
/-- Pointwise smaller pending distances: no more robots are off their target. -/
theorem α_cnt_le_of_pending_le {cfg cfg' : Config n}
    (h : ∀ i, pending cfg' i ≤ pending cfg i) : cnt cfg' ≤ cnt cfg := by
  unfold cnt
  apply Finset.card_le_card
  intro i hi
  rw [Finset.mem_filter] at hi ⊢
  refine ⟨Finset.mem_univ _, fun h0 => hi.2 ?_⟩
  exact le_antisymm (h0 ▸ h i) (α_pending_nonneg cfg' i)

omit [NeZero n] in
/-- Pointwise smaller pending distances: the total does not grow. -/
theorem α_total_le_of_pending_le {cfg cfg' : Config n}
    (h : ∀ i, pending cfg' i ≤ pending cfg i) : total cfg' ≤ total cfg :=
  Finset.sum_le_sum fun i _ => h i

omit [NeZero n] in
/-- Pointwise smaller pending distances and one robot that reached its target:
fewer robots are off their target. -/
theorem α_cnt_lt_of_pending {cfg cfg' : Config n}
    (h : ∀ i, pending cfg' i ≤ pending cfg i) (j : Fin n)
    (hj' : pending cfg' j = 0) (hj : pending cfg j ≠ 0) : cnt cfg' < cnt cfg := by
  unfold cnt
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨j, ?_, ?_⟩
    · rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hj⟩
    · rw [Finset.mem_filter]
      exact fun hmem => hmem.2 hj'
  · intro i hi
    rw [Finset.mem_filter] at hi ⊢
    refine ⟨Finset.mem_univ _, fun h0 => hi.2 ?_⟩
    exact le_antisymm (h0 ▸ h i) (α_pending_nonneg cfg' i)

omit [NeZero n] in
/-- Pointwise smaller pending distances and one robot that gained `δ`: the
total loses `δ`. -/
theorem α_total_le_sub_of_pending {cfg cfg' : Config n} {δ : ℝ}
    (h : ∀ i, pending cfg' i ≤ pending cfg i) (j : Fin n)
    (hj : pending cfg' j ≤ pending cfg j - δ) : total cfg' ≤ total cfg - δ := by
  unfold total
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have := Finset.sum_le_sum (s := Finset.univ.erase j) fun i _ => h i
  linarith

omit [NeZero n] in
/-- Pointwise smaller pending distances and one robot that gained `δ`: the
floor of the total drops. -/
theorem α_floor_total_lt_of_pending {cfg cfg' : Config n} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ i, pending cfg' i ≤ pending cfg i) (j : Fin n)
    (hj : pending cfg' j ≤ pending cfg j - δ) :
    ⌊total cfg' / δ⌋₊ < ⌊total cfg / δ⌋₊ := by
  have hsub := α_total_le_sub_of_pending h j hj
  have hd : δ ≤ total cfg := by
    have h1 : pending cfg j ≤ total cfg :=
      Finset.single_le_sum (fun i _ => α_pending_nonneg cfg i) (Finset.mem_univ j)
    have h2 := α_pending_nonneg cfg' j
    linarith
  exact floor_div_lt_floor_div hδ hd hsub

omit [NeZero n] in
/-- Unchanged colours, both configurations outside the goal: the same number of A robots. -/
theorem α_countA_eq_of_colours {cfg cfg' : Config n} (hng : ¬ Gathered cfg)
    (hng' : ¬ Gathered cfg') (hc : ∀ i, (cfg' i).2 = (cfg i).2) : countA cfg' = countA cfg := by
  unfold countA
  rw [ite_eq_right hng, ite_eq_right hng']
  congr 1
  exact Finset.filter_congr fun i _ => by rw [hc i]

/-- A gathered configuration has a strictly smaller measure than any configuration of positive rank. -/
theorem α_lt_of_gathered {δ : ℝ} {cfg cfg' : Config n} (hg' : Gathered cfg')
    (hr : rank cfg ≠ 0) : measure δ cfg' < measure δ cfg := by
  refine lt_of_le_of_ne ?_ ?_
  · rw [measure_gathered hg']
    exact bot_le_measure δ cfg
  · intro h
    have := (measure_eq_iff.mp h).2.1
    rw [rank_gathered hg'] at this
    exact hr this.symm

/-- A configuration outside the goal occupies at least two positions. -/
theorem α_two_le_card_seenSet {cfg : Config n} (hng : ¬ Gathered cfg) :
    2 ≤ (seenSet cfg).card := by
  have hpos := Finset.card_pos.mpr (seenSet_nonempty cfg)
  by_contra hlt
  have h1 : (seenSet cfg).card = 1 := by omega
  obtain ⟨g, hg⟩ := Finset.card_eq_one.mp h1
  exact hng (gathered_of_seenSet_eq hg)

/-! ## The pending distance and the witness in each phase -/

omit [NeZero n] in
/-- All A, three or more positions: the pending distance is the distance to the nearest end. -/
theorem α_pending_allA3 {cfg : Config n} (h : AllA3 cfg) (i : Fin n) :
    pending cfg i = min (dist (cfg i).1 (ends cfg).1) (dist (cfg i).1 (ends cfg).2) := by
  unfold pending
  rw [ite_eq_left h.1, ite_eq_left h.2]

omit [NeZero n] in
/-- AA: no pending distance. -/
theorem α_pending_AA {cfg : Config n} (h : PhaseAA cfg) (i : Fin n) : pending cfg i = 0 := by
  unfold pending
  rw [ite_eq_left h.1, ite_eq_right (by rw [h.2]; omega)]

/-- All B: no pending distance. -/
theorem α_pending_allB {cfg : Config n} (h : support cfg A = ∅) (i : Fin n) :
    pending cfg i = 0 := by
  unfold pending
  rw [ite_eq_right (support_B_ne_empty_of_A_empty h), ite_eq_left h]

/-- All A, three or more positions: the witnesses are the inner robots. -/
theorem α_witness_allA3 {cfg : Config n} (h : AllA3 cfg) (i : Fin n) :
    Witness cfg i ↔ (cfg i).1 ≠ (ends cfg).1 ∧ (cfg i).1 ≠ (ends cfg).2 := by
  have hng := not_gathered_of_two_le A (by have := h.2; omega : 2 ≤ (support cfg A).card)
  have hA := A_ne_empty_of_card (by norm_num : 1 ≤ 3) h.2
  have h2 : (support cfg A).card ≠ 2 := by have := h.2; omega
  unfold Witness
  rw [ite_eq_right hng, ite_eq_right hA, ite_eq_left h.1, ite_eq_right h2]

/-- AA: every robot is a witness. -/
theorem α_witness_AA {cfg : Config n} (h : PhaseAA cfg) (i : Fin n) : Witness cfg i := by
  have hng := not_gathered_of_two_le A h.2.ge
  have hA := A_ne_empty_of_card (by norm_num : 1 ≤ 2) h.2.ge
  unfold Witness
  rw [ite_eq_right hng, ite_eq_right hA, ite_eq_left h.1, ite_eq_left h.2]
  trivial

omit [NeZero n] in
/-- All B: the witnesses are the robots at an end. -/
theorem α_witness_allB {cfg : Config n} (h : AllB cfg) (i : Fin n) :
    Witness cfg i ↔ (cfg i).1 = (ends cfg).1 ∨ (cfg i).1 = (ends cfg).2 := by
  unfold Witness
  rw [ite_eq_right h.2, ite_eq_left h.1]

/-! ## Phase AA*A / AAA: all A, three or more positions (Lemma 9) -/

section AllA3Phase

variable {δ : ℝ} {act : Set (Fin n)} {τ : Fin n → ℝ} {cfg cfg' : Config n}

omit [NeZero n] in
/-- The nearest-end distance is at most the distance to either end. -/
theorem α_min_le_of_end {x e p q : P} (he : e = p ∨ e = q) :
    min (dist x p) (dist x q) ≤ dist x e := by
  rcases he with rfl | rfl
  · exact min_le_left _ _
  · exact min_le_right _ _

/-- Lemma 9: no robot changes its colour. -/
theorem α_allA3_colour (hInv : Inv cfg) (hph : AllA3 cfg) (hs : IsAwareStep δ act τ cfg cfg')
    (i : Fin n) : (cfg' i).2 = (cfg i).2 := by
  by_cases hi : i ∈ act
  · by_cases hp : (cfg i).1 = (ends cfg).1 ∨ (cfg i).1 = (ends cfg).2
    · rw [step_allA_endpoint hInv hs i hph.1 hph.2 hi hp]
    · exact (step_allA_inner hInv hs i hph.1 hph.2 hi (not_or.mp hp)).1
  · rw [step_idle hs i hi]

/-- Lemma 9: a robot at an end does not change. -/
theorem α_allA3_end_fixed (hInv : Inv cfg) (hph : AllA3 cfg) (hs : IsAwareStep δ act τ cfg cfg')
    (i : Fin n) (hp : (cfg i).1 = (ends cfg).1 ∨ (cfg i).1 = (ends cfg).2) : cfg' i = cfg i := by
  by_cases hi : i ∈ act
  · exact step_allA_endpoint hInv hs i hph.1 hph.2 hi hp
  · exact step_idle hs i hi

/-- Lemma 9: an active inner robot heads to a nearest end `e`, and its pending
distance is `dist x e`. -/
theorem α_allA3_inner_bound (hInv : Inv cfg) (hph : AllA3 cfg) (hs : IsAwareStep δ act τ cfg cfg')
    (i : Fin n) (hi : i ∈ act) (hin : (cfg i).1 ≠ (ends cfg).1 ∧ (cfg i).1 ≠ (ends cfg).2) :
    ∃ e, (e = (ends cfg).1 ∨ e = (ends cfg).2) ∧ (cfg' i).1 = stopPoint (cfg i).1 e (τ i) δ ∧
      dist (cfg i).1 e = min (dist (cfg i).1 (ends cfg).1) (dist (cfg i).1 (ends cfg).2) := by
  obtain ⟨-, e, he, hd1, hd2, hx'⟩ := step_allA_inner hInv hs i hph.1 hph.2 hi hin
  exact ⟨e, he, hx', le_antisymm (le_min hd1 hd2) (α_min_le_of_end he)⟩

/-- Lemma 9: after the round there is still no B robot. -/
theorem α_allA3_B_empty (hInv : Inv cfg) (hph : AllA3 cfg) (hs : IsAwareStep δ act τ cfg cfg') :
    support cfg' B = ∅ := by
  rw [α_support_eq_empty_iff]
  intro i
  rw [α_allA3_colour hInv hph hs i]
  exact (α_support_eq_empty_iff cfg B).mp hph.1 i

/-- In every round every new position lies in the old LDS (lane R's `step_mem_segment`, as a set). -/
theorem α_step_sub (hInv : Inv cfg) (hs : IsAwareStep δ act τ cfg cfg') :
    ∀ x ∈ seenSet cfg', x ∈ segment ℝ (ends cfg).1 (ends cfg).2 := by
  intro x hx
  obtain ⟨i, rfl⟩ := (mem_seenSet_iff cfg' x).mp hx
  exact step_mem_segment hInv hs i

/-- Lemma 9: both old ends are still occupied. -/
theorem α_allA3_ends_mem (hInv : Inv cfg) (hph : AllA3 cfg) (hs : IsAwareStep δ act τ cfg cfg') :
    (ends cfg).1 ∈ seenSet cfg' ∧ (ends cfg).2 ∈ seenSet cfg' := by
  obtain ⟨j, hj⟩ := (mem_seenSet_iff cfg _).mp (ends_mem cfg).1
  obtain ⟨k, hk⟩ := (mem_seenSet_iff cfg _).mp (ends_mem cfg).2
  constructor
  · refine (mem_seenSet_iff cfg' _).mpr ⟨j, ?_⟩
    rw [α_allA3_end_fixed hInv hph hs j (Or.inl hj), hj]
  · refine (mem_seenSet_iff cfg' _).mpr ⟨k, ?_⟩
    rw [α_allA3_end_fixed hInv hph hs k (Or.inr hk), hk]

/-- Lemma 9: the new LDS is the old one, in some order. -/
theorem α_allA3_ends (hInv : Inv cfg) (hph : AllA3 cfg) (hs : IsAwareStep δ act τ cfg cfg') :
    ((ends cfg').1 = (ends cfg).1 ∧ (ends cfg').2 = (ends cfg).2) ∨
      ((ends cfg').1 = (ends cfg).2 ∧ (ends cfg').2 = (ends cfg).1) :=
  isLongestPair_endpoints (α_allA3_ends_mem hInv hph hs).1 (α_allA3_ends_mem hInv hph hs).2
    (ends_ne_of_three hInv hph.1 hph.2).1 (α_step_sub hInv hs) (ends_isLongestPair cfg')

/-- Lemma 9: `dis` is unchanged. -/
theorem α_allA3_ldsLength (hInv : Inv cfg) (hph : AllA3 cfg) (hs : IsAwareStep δ act τ cfg cfg') :
    ldsLength cfg' = ldsLength cfg := by
  unfold ldsLength
  rcases α_allA3_ends hInv hph hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, dist_comm]

/-- Lemma 9: the nearest-end distance is computed from the same pair of ends. -/
theorem α_allA3_min_eq (hInv : Inv cfg) (hph : AllA3 cfg) (hs : IsAwareStep δ act τ cfg cfg')
    (x : P) : min (dist x (ends cfg').1) (dist x (ends cfg').2) =
      min (dist x (ends cfg).1) (dist x (ends cfg).2) := by
  rcases α_allA3_ends hInv hph hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, min_comm]

/-- Lemma 9: the robots are not gathered after the round. -/
theorem α_allA3_not_gathered' (hInv : Inv cfg) (hph : AllA3 cfg)
    (hs : IsAwareStep δ act τ cfg cfg') : ¬ Gathered cfg' := by
  intro hg
  obtain ⟨g, hg⟩ := seenSet_eq_singleton_of_gathered hg
  have h1 := (α_allA3_ends_mem hInv hph hs).1
  have h2 := (α_allA3_ends_mem hInv hph hs).2
  rw [hg, Finset.mem_singleton] at h1 h2
  exact (ends_ne_of_three hInv hph.1 hph.2).1 (h1.trans h2.symm)

/-- Lemma 9: the next configuration is all A with three or more positions, or AA. -/
theorem α_allA3_phase' (hInv : Inv cfg) (hph : AllA3 cfg) (hs : IsAwareStep δ act τ cfg cfg') :
    AllA3 cfg' ∨ PhaseAA cfg' := by
  have hB' := α_allA3_B_empty hInv hph hs
  have hcard : 2 ≤ (support cfg' A).card := by
    rw [← seenSet_eq_A_of_B_empty hB']
    exact α_two_le_card_seenSet (α_allA3_not_gathered' hInv hph hs)
  by_cases h2 : (support cfg' A).card = 2
  · exact Or.inr ⟨hB', h2⟩
  · exact Or.inl ⟨hB', by omega⟩

/-- Lemma 9: the number of A robots is unchanged. -/
theorem α_allA3_countA (hInv : Inv cfg) (hph : AllA3 cfg) (hs : IsAwareStep δ act τ cfg cfg') :
    countA cfg' = countA cfg :=
  α_countA_eq_of_colours (not_gathered_of_two_le A (by have := hph.2; omega))
    (α_allA3_not_gathered' hInv hph hs) (α_allA3_colour hInv hph hs)

/-- Lemma 9: no pending distance grows. -/
theorem α_allA3_pending_le (hδ : 0 < δ) (hInv : Inv cfg) (hph : AllA3 cfg)
    (hs : IsAwareStep δ act τ cfg cfg') (i : Fin n) : pending cfg' i ≤ pending cfg i := by
  rcases α_allA3_phase' hInv hph hs with h' | h'
  · rw [α_pending_allA3 h', α_pending_allA3 hph, α_allA3_min_eq hInv hph hs]
    by_cases hp : (cfg i).1 = (ends cfg).1 ∨ (cfg i).1 = (ends cfg).2
    · rw [α_allA3_end_fixed hInv hph hs i hp]
    · by_cases hi : i ∈ act
      · obtain ⟨e, he, hx', hmin⟩ := α_allA3_inner_bound hInv hph hs i hi (not_or.mp hp)
        rw [hx', ← hmin]
        exact (α_min_le_of_end he).trans (dist_stopPoint_le hδ)
      · rw [step_idle hs i hi]
  · rw [α_pending_AA h']
    exact α_pending_nonneg cfg i

set_option linter.unusedVariables false in
/-- Lemma 9: the invariant is kept. -/
theorem inv_step_allA3 (hδ : 0 < δ) (hInv : Inv cfg) (hph : AllA3 cfg)
    (hs : IsAwareStep δ act τ cfg cfg') : Inv cfg' :=
  ⟨(ends_of_subset (α_step_sub hInv hs)).1, Or.inl (α_allA3_B_empty hInv hph hs)⟩

/-- Lemma 9: the measure does not increase. -/
theorem measure_le_allA3 (hδ : 0 < δ) (hInv : Inv cfg) (hph : AllA3 cfg)
    (hs : IsAwareStep δ act τ cfg cfg') : measure δ cfg' ≤ measure δ cfg := by
  have hlen := α_allA3_ldsLength hInv hph hs
  have hpend := α_allA3_pending_le hδ hInv hph hs
  refine measure_le_of (by rw [hlen]) fun _ => ?_
  rcases α_allA3_phase' hInv hph hs with h' | h'
  · refine Or.inr ⟨by rw [rank_allA3 h', rank_allA3 hph], Or.inr ⟨α_allA3_countA hInv hph hs, ?_⟩⟩
    rcases lt_or_eq_of_le (α_cnt_le_of_pending_le hpend) with hc | hc
    · exact Or.inl hc
    · exact Or.inr ⟨hc, floor_div_le_floor_div hδ
        (Finset.sum_nonneg fun i _ => α_pending_nonneg cfg' i) (α_total_le_of_pending_le hpend)⟩
  · left
    rw [rank_AA h', rank_allA3 hph]
    omega

set_option linter.unusedVariables false in
/-- Lemma 9: outside the goal an inner robot exists, and it is a witness. -/
theorem witness_exists_allA3 (hδ : 0 < δ) (hInv : Inv cfg) (hph : AllA3 cfg)
    (hs : IsAwareStep δ act τ cfg cfg') (hng : ¬ Gathered cfg) : ∃ i, Witness cfg i := by
  obtain ⟨-, i, hi⟩ := ends_ne_of_three hInv hph.1 hph.2
  exact ⟨i, (α_witness_allA3 hph i).mpr hi⟩

/-- Lemma 9: the activation of an inner robot makes the measure drop (it
reaches an end, or travels at least `δ`). -/
theorem witness_progress_allA3 (hδ : 0 < δ) (hInv : Inv cfg) (hph : AllA3 cfg)
    (hs : IsAwareStep δ act τ cfg cfg') {i : Fin n} (hw : Witness cfg i) (hi : i ∈ act) :
    measure δ cfg' < measure δ cfg := by
  have hin := (α_witness_allA3 hph i).mp hw
  have hlen := α_allA3_ldsLength hInv hph hs
  have hpend := α_allA3_pending_le hδ hInv hph hs
  refine measure_lt_of (by rw [hlen]) fun _ => ?_
  rcases α_allA3_phase' hInv hph hs with h' | h'
  · refine Or.inr ⟨by rw [rank_allA3 h', rank_allA3 hph], Or.inr ⟨α_allA3_countA hInv hph hs, ?_⟩⟩
    obtain ⟨e, he, hx', hmin⟩ := α_allA3_inner_bound hInv hph hs i hi hin
    have hpi : pending cfg i = dist (cfg i).1 e := by rw [α_pending_allA3 hph, hmin]
    have hxe : (cfg i).1 ≠ e := by
      rcases he with rfl | rfl
      · exact hin.1
      · exact hin.2
    by_cases hreach : stopPoint (cfg i).1 e (τ i) δ = e
    · left
      apply α_cnt_lt_of_pending hpend i
      · rw [α_pending_allA3 h', α_allA3_min_eq hInv hph hs, hx', hreach]
        rcases he with rfl | rfl
        · rw [dist_self]
          exact min_eq_left dist_nonneg
        · rw [dist_self]
          exact min_eq_right dist_nonneg
      · rw [hpi]
        exact dist_ne_zero.mpr hxe
    · have hprog := (stopPoint_progress hδ hreach).2
      rcases lt_or_eq_of_le (α_cnt_le_of_pending_le hpend) with hc | hc
      · exact Or.inl hc
      · refine Or.inr ⟨hc, α_floor_total_lt_of_pending hδ hpend i ?_⟩
        rw [α_pending_allA3 h', α_allA3_min_eq hInv hph hs, hx', hpi]
        exact (α_min_le_of_end he).trans hprog
  · left
    rw [rank_AA h', rank_allA3 hph]
    omega

/-- Lemma 9: a witness that did not make the measure drop was idle, and stays a witness. -/
theorem witness_stable_allA3 (hδ : 0 < δ) (hInv : Inv cfg) (hph : AllA3 cfg)
    (hs : IsAwareStep δ act τ cfg cfg') {i : Fin n} (hw : Witness cfg i)
    (heq : measure δ cfg' = measure δ cfg) : Witness cfg' i := by
  have hin := (α_witness_allA3 hph i).mp hw
  have hi : i ∉ act := fun hi =>
    absurd heq (ne_of_lt (witness_progress_allA3 hδ hInv hph hs hw hi))
  have hfix := step_idle hs i hi
  rcases α_allA3_phase' hInv hph hs with h' | h'
  · rw [α_witness_allA3 h', hfix]
    rcases α_allA3_ends hInv hph hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
      exact hin
    · rw [h1, h2]
      exact ⟨hin.2, hin.1⟩
  · exfalso
    have := (measure_eq_iff.mp heq).2.1
    rw [rank_AA h', rank_allA3 hph] at this
    omega

end AllA3Phase

/-! ## Phase AA: all A at exactly two positions (Lemma 10) -/

section AAPhase

variable {δ : ℝ} {act : Set (Fin n)} {τ : Fin n → ℝ} {cfg cfg' : Config n}

/-- AA: every robot is at an end. -/
theorem α_AA_pos_cases (hInv : Inv cfg) (hph : PhaseAA cfg) (i : Fin n) :
    (cfg i).1 = (ends cfg).1 ∨ (cfg i).1 = (ends cfg).2 := by
  have h := own_mem_seenSet cfg i
  rw [(seenSet_eq_ends_of_AA hInv hph.1 hph.2).1, Finset.mem_insert, Finset.mem_singleton] at h
  exact h

omit [NeZero n] in
/-- Without B robots every robot is A. -/
theorem α_colour_A_of_B_empty {cfg : Config n} (hB : support cfg B = ∅) (i : Fin n) :
    (cfg i).2 = A :=
  (colour_cases (cfg i).2).resolve_right ((α_support_eq_empty_iff cfg B).mp hB i)

/-- Lemma 10 (2), Lemma 13 (4): a round in which every new position is the
midpoint or a non-rigid move from an end towards the midpoint, and which does
not gather the robots, shrinks `dis` by at least `2δ`, so the first component
of the measure drops. -/
theorem α_far_round (hδ : 0 < δ) (hne : (ends cfg).1 ≠ (ends cfg).2)
    (hsub : ∀ x ∈ seenSet cfg', x ∈ segment ℝ (ends cfg).1 (ends cfg).2)
    (hmoves : ∀ i, (cfg' i).1 = mid cfg ∨ ∃ x, (x = (ends cfg).1 ∨ x = (ends cfg).2) ∧
      (cfg' i).1 = stopPoint x (mid cfg) (τ i) δ)
    (hng : ¬ Gathered cfg') : ⌊ldsLength cfg' / δ⌋₊ < ⌊ldsLength cfg / δ⌋₊ := by
  have hL : ldsLength cfg = dist (ends cfg).1 (ends cfg).2 := rfl
  have hmp : dist (ends cfg).1 (mid cfg) = ldsLength cfg / 2 := dist_midpoint_left _ _
  have hmq : dist (ends cfg).2 (mid cfg) = ldsLength cfg / 2 := dist_midpoint_right _ _
  have hLpos : 0 < ldsLength cfg := dist_pos.mpr hne
  -- some robot is off the midpoint, and it came from an end without reaching the midpoint
  have hoff : ∃ i, (cfg' i).1 ≠ mid cfg := by
    by_contra hall
    exact hng ⟨mid cfg, fun i => not_not.mp fun h => hall ⟨i, h⟩⟩
  obtain ⟨i, hi⟩ := hoff
  obtain ⟨x, hx, hxi⟩ := (hmoves i).resolve_left hi
  have hxm : dist x (mid cfg) = ldsLength cfg / 2 := by
    rcases hx with rfl | rfl
    · exact hmp
    · exact hmq
  rw [hxi] at hi
  have hprog := (stopPoint_progress hδ hi).2
  have hpos : 0 < dist (stopPoint x (mid cfg) (τ i) δ) (mid cfg) := dist_pos.mpr hi
  have h2δ : 2 * δ < ldsLength cfg := by linarith
  -- every new position is at distance at least `δ` from both ends
  have hfar : ∀ y ∈ seenSet cfg', δ ≤ dist y (ends cfg).1 ∧ δ ≤ dist y (ends cfg).2 := by
    intro y hy
    obtain ⟨j, rfl⟩ := (mem_seenSet_iff cfg' y).mp hy
    rcases hmoves j with hj | ⟨z, hz, hj⟩
    · rw [hj, dist_comm (mid cfg) (ends cfg).1, dist_comm (mid cfg) (ends cfg).2, hmp, hmq]
      constructor <;> linarith
    · rw [hj]
      by_cases hr : stopPoint z (mid cfg) (τ j) δ = mid cfg
      · rw [hr, dist_comm (mid cfg) (ends cfg).1, dist_comm (mid cfg) (ends cfg).2, hmp, hmq]
        constructor <;> linarith
      · have hpr := (stopPoint_progress hδ hr).1
        have hzy : dist z (stopPoint z (mid cfg) (τ j) δ) ≤ dist z (mid cfg) :=
          (segment_dist_le (left_mem_segment ℝ z (mid cfg))
            (stopPoint_mem_segment z (mid cfg) (τ j) δ)).1
        rcases hz with rfl | rfl
        · refine ⟨by rw [dist_comm]; exact hpr, ?_⟩
          have htri := dist_triangle (ends cfg).1 (stopPoint (ends cfg).1 (mid cfg) (τ j) δ)
            (ends cfg).2
          linarith
        · refine ⟨?_, by rw [dist_comm]; exact hpr⟩
          have htri := dist_triangle (ends cfg).2 (stopPoint (ends cfg).2 (mid cfg) (τ j) δ)
            (ends cfg).1
          rw [dist_comm (ends cfg).2 (ends cfg).1] at htri
          linarith
  have hle := ldsLength_le_of_far hsub hfar
  exact floor_div_lt_floor_div hδ (by linarith) (by linarith)

set_option linter.unusedVariables false in
/-- Lemma 10: the invariant is kept (the A robots after the round are the idle
robots, which sit at old ends that are still occupied, hence at new ends). -/
theorem inv_step_AA (hδ : 0 < δ) (hInv : Inv cfg) (hph : PhaseAA cfg)
    (hs : IsAwareStep δ act τ cfg cfg') : Inv cfg' := by
  have hsub := α_step_sub hInv hs
  refine ⟨(ends_of_subset hsub).1, Or.inr (Or.inr ?_)⟩
  intro x hx
  obtain ⟨j, hj, rfl⟩ := (mem_support_iff cfg' A x).mp hx
  have hjidle : j ∉ act := by
    intro hj'
    rw [step_AA hInv hs j hph.1 hph.2 hj'] at hj
    have hBA : (B : Fin 2) ≠ A := by decide
    exact hBA hj
  have hmem := own_mem_seenSet cfg' j
  rw [step_idle hs j hjidle] at hj hmem ⊢
  rcases end_of_subset_mem hsub (α_AA_pos_cases hInv hph j) hmem with h | h
  · rw [h]
    exact Finset.mem_insert_self _ _
  · rw [h]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

/-- Lemma 10: a round with at least one active robot makes the measure drop:
to the bottom if the robots gather, to a mixed phase of rank `1` or `2` if some
robot was idle, and otherwise (all B) by `2δ` in `dis`. -/
theorem α_AA_lt_of_active (hδ : 0 < δ) (hInv : Inv cfg) (hph : PhaseAA cfg)
    (hs : IsAwareStep δ act τ cfg cfg') {i0 : Fin n} (hi0 : i0 ∈ act) :
    measure δ cfg' < measure δ cfg := by
  have hsub := α_step_sub hInv hs
  have hInv' := inv_step_AA hδ hInv hph hs
  have hlen := floor_div_le_floor_div hδ (ldsLength_nonneg cfg') (ends_of_subset hsub).2
  by_cases hg' : Gathered cfg'
  · exact α_lt_of_gathered hg' (by rw [rank_AA hph]; omega)
  have hB' : support cfg' B ≠ ∅ := Finset.ne_empty_of_mem ((mem_support_iff cfg' B _).mpr
    ⟨i0, by rw [step_AA hInv hs i0 hph.1 hph.2 hi0], rfl⟩)
  by_cases hidle : ∃ j, j ∉ act
  · obtain ⟨j, hj⟩ := hidle
    have hA' : support cfg' A ≠ ∅ := Finset.ne_empty_of_mem ((mem_support_iff cfg' A _).mpr
      ⟨j, by rw [step_idle hs j hj]; exact α_colour_A_of_B_empty hph.1 j, rfl⟩)
    refine measure_lt_of hlen fun _ => Or.inl ?_
    rw [rank_AA hph]
    rcases card_A_le_two_of_mixed hInv' hA' hB' with h1 | h2
    · rw [rank_oneA ⟨h1, hB', hg'⟩]
      omega
    · rw [rank_twoA ⟨h2, hB'⟩]
      omega
  · have hall : ∀ i, i ∈ act := fun i => not_not.mp fun h => hidle ⟨i, h⟩
    have hmoves : ∀ i, (cfg' i).1 = mid cfg ∨ ∃ x, (x = (ends cfg).1 ∨ x = (ends cfg).2) ∧
        (cfg' i).1 = stopPoint x (mid cfg) (τ i) δ := fun i =>
      Or.inr ⟨(cfg i).1, α_AA_pos_cases hInv hph i, by rw [step_AA hInv hs i hph.1 hph.2 (hall i)]⟩
    have hlt := α_far_round hδ (seenSet_eq_ends_of_AA hInv hph.1 hph.2).2 hsub hmoves hg'
    exact measure_lt_of hlt.le fun h => absurd h (ne_of_lt hlt)

/-- Lemma 10: the measure does not increase. -/
theorem measure_le_AA (hδ : 0 < δ) (hInv : Inv cfg) (hph : PhaseAA cfg)
    (hs : IsAwareStep δ act τ cfg cfg') : measure δ cfg' ≤ measure δ cfg := by
  by_cases hact : ∃ i, i ∈ act
  · obtain ⟨i, hi⟩ := hact
    exact (α_AA_lt_of_active hδ hInv hph hs hi).le
  · have hcfg : cfg' = cfg := funext fun i => step_idle hs i fun hi => hact ⟨i, hi⟩
    rw [hcfg]

set_option linter.unusedVariables false in
/-- Lemma 10: every robot is a witness. -/
theorem witness_exists_AA (hδ : 0 < δ) (hInv : Inv cfg) (hph : PhaseAA cfg)
    (hs : IsAwareStep δ act τ cfg cfg') (hng : ¬ Gathered cfg) : ∃ i, Witness cfg i :=
  ⟨0, α_witness_AA hph 0⟩

/-- Lemma 10: a witness that did not make the measure drop was idle, and so was
every robot; the configuration is unchanged. -/
theorem witness_stable_AA (hδ : 0 < δ) (hInv : Inv cfg) (hph : PhaseAA cfg)
    (hs : IsAwareStep δ act τ cfg cfg') {i : Fin n} (hw : Witness cfg i)
    (heq : measure δ cfg' = measure δ cfg) : Witness cfg' i := by
  by_cases hact : ∃ j, j ∈ act
  · obtain ⟨j, hj⟩ := hact
    exact absurd heq (ne_of_lt (α_AA_lt_of_active hδ hInv hph hs hj))
  · have hcfg : cfg' = cfg := funext fun j => step_idle hs j fun hj => hact ⟨j, hj⟩
    rw [hcfg]
    exact hw

set_option linter.unusedVariables false in
/-- Lemma 10: the activation of any robot makes the measure drop. -/
theorem witness_progress_AA (hδ : 0 < δ) (hInv : Inv cfg) (hph : PhaseAA cfg)
    (hs : IsAwareStep δ act τ cfg cfg') {i : Fin n} (hw : Witness cfg i) (hi : i ∈ act) :
    measure δ cfg' < measure δ cfg :=
  α_AA_lt_of_active hδ hInv hph hs hi

end AAPhase

/-! ## Phase BB*B / BBB: all B (Lemma 12) -/

section AllBPhase

variable {δ : ℝ} {act : Set (Fin n)} {τ : Fin n → ℝ} {cfg cfg' : Config n}

/-- Lemma 12: no robot moves. -/
theorem α_allB_pos (hInv : Inv cfg) (hph : AllB cfg) (hs : IsAwareStep δ act τ cfg cfg')
    (i : Fin n) : (cfg' i).1 = (cfg i).1 := by
  by_cases hi : i ∈ act
  · exact (step_allB hInv hs i hph.1 hi).1
  · rw [step_idle hs i hi]

/-- Lemma 12: the occupied positions are unchanged. -/
theorem α_allB_seenSet (hInv : Inv cfg) (hph : AllB cfg) (hs : IsAwareStep δ act τ cfg cfg') :
    seenSet cfg' = seenSet cfg := by
  ext x
  rw [mem_seenSet_iff, mem_seenSet_iff]
  exact exists_congr fun i => by rw [α_allB_pos hInv hph hs i]

/-- Lemma 12: the LDS is unchanged. -/
theorem α_allB_ends (hInv : Inv cfg) (hph : AllB cfg) (hs : IsAwareStep δ act τ cfg cfg') :
    ends cfg' = ends cfg := by
  unfold ends
  rw [α_allB_seenSet hInv hph hs]

/-- Lemma 12: `dis` is unchanged. -/
theorem α_allB_ldsLength (hInv : Inv cfg) (hph : AllB cfg) (hs : IsAwareStep δ act τ cfg cfg') :
    ldsLength cfg' = ldsLength cfg := by
  unfold ldsLength
  rw [α_allB_ends hInv hph hs]

/-- Lemma 12: the robots are not gathered after the round. -/
theorem α_allB_not_gathered' (hInv : Inv cfg) (hph : AllB cfg)
    (hs : IsAwareStep δ act τ cfg cfg') : ¬ Gathered cfg' := by
  rintro ⟨g, hg⟩
  refine hph.2 ⟨g, fun i => ?_⟩
  rw [← α_allB_pos hInv hph hs i]
  exact hg i

/-- Lemma 12: the A robots after the round sit at the ends. -/
theorem α_allB_A_sub (hInv : Inv cfg) (hph : AllB cfg) (hs : IsAwareStep δ act τ cfg cfg') :
    support cfg' A ⊆ {(ends cfg).1, (ends cfg).2} := by
  intro x hx
  obtain ⟨j, hj, rfl⟩ := (mem_support_iff cfg' A x).mp hx
  have hnotA : (cfg j).2 ≠ A := (α_support_eq_empty_iff cfg A).mp hph.1 j
  by_cases hjact : j ∈ act
  · rw [(step_allB hInv hs j hph.1 hjact).2] at hj
    by_cases hend : (cfg j).1 = (ends cfg).1 ∨ (cfg j).1 = (ends cfg).2
    · rw [α_allB_pos hInv hph hs j]
      rcases hend with h | h
      · rw [h]
        exact Finset.mem_insert_self _ _
      · rw [h]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    · rw [ite_eq_right hend] at hj
      exact absurd hj hnotA
  · rw [step_idle hs j hjact] at hj
    exact absurd hj hnotA

/-- Lemma 12: an active robot not at an end does not change. -/
theorem α_allB_unchanged (hInv : Inv cfg) (hph : AllB cfg) (hs : IsAwareStep δ act τ cfg cfg')
    (i : Fin n) (hno : i ∈ act → ¬ ((cfg i).1 = (ends cfg).1 ∨ (cfg i).1 = (ends cfg).2)) :
    cfg' i = cfg i := by
  by_cases hi : i ∈ act
  · refine Prod.ext (α_allB_pos hInv hph hs i) ?_
    rw [(step_allB hInv hs i hph.1 hi).2, ite_eq_right (hno hi)]
  · exact step_idle hs i hi

set_option linter.unusedVariables false in
/-- Lemma 12: the invariant is kept. -/
theorem inv_step_allB (hδ : 0 < δ) (hInv : Inv cfg) (hph : AllB cfg)
    (hs : IsAwareStep δ act τ cfg cfg') : Inv cfg' := by
  have he := α_allB_ends hInv hph hs
  refine ⟨?_, Or.inr (Or.inr ?_)⟩
  · rw [α_allB_seenSet hInv hph hs, he]
    exact hInv.1
  · rw [he]
    exact α_allB_A_sub hInv hph hs

/-- Lemma 12: an active robot at an end turns A, and the rank drops from `4`
to `3` (AA), `2` (two A positions) or `1` (one A position). -/
theorem α_allB_lt_of_active_end (hδ : 0 < δ) (hInv : Inv cfg) (hph : AllB cfg)
    (hs : IsAwareStep δ act τ cfg cfg') {i : Fin n} (hi : i ∈ act)
    (hend : (cfg i).1 = (ends cfg).1 ∨ (cfg i).1 = (ends cfg).2) :
    measure δ cfg' < measure δ cfg := by
  have hInv' := inv_step_allB hδ hInv hph hs
  have hng' := α_allB_not_gathered' hInv hph hs
  have hA' : support cfg' A ≠ ∅ := Finset.ne_empty_of_mem ((mem_support_iff cfg' A _).mpr
    ⟨i, by rw [(step_allB hInv hs i hph.1 hi).2, ite_eq_left hend], rfl⟩)
  refine measure_lt_of (by rw [α_allB_ldsLength hInv hph hs]) fun _ => Or.inl ?_
  rw [rank_allB hph]
  by_cases hB' : support cfg' B = ∅
  · have hle : (support cfg' A).card ≤ 2 :=
      (Finset.card_le_card (α_allB_A_sub hInv hph hs)).trans Finset.card_le_two
    have hge : 2 ≤ (support cfg' A).card := by
      rw [← seenSet_eq_A_of_B_empty hB']
      exact α_two_le_card_seenSet hng'
    rw [rank_AA ⟨hB', by omega⟩]
    omega
  · rcases card_A_le_two_of_mixed hInv' hA' hB' with h1 | h2
    · rw [rank_oneA ⟨h1, hB', hng'⟩]
      omega
    · rw [rank_twoA ⟨h2, hB'⟩]
      omega

/-- Lemma 12: the measure does not increase. -/
theorem measure_le_allB (hδ : 0 < δ) (hInv : Inv cfg) (hph : AllB cfg)
    (hs : IsAwareStep δ act τ cfg cfg') : measure δ cfg' ≤ measure δ cfg := by
  by_cases h : ∃ i, i ∈ act ∧ ((cfg i).1 = (ends cfg).1 ∨ (cfg i).1 = (ends cfg).2)
  · obtain ⟨i, hi, hend⟩ := h
    exact (α_allB_lt_of_active_end hδ hInv hph hs hi hend).le
  · have hcfg : cfg' = cfg := funext fun i =>
      α_allB_unchanged hInv hph hs i fun hi hend => h ⟨i, hi, hend⟩
    rw [hcfg]

set_option linter.unusedVariables false in
/-- Lemma 12: a robot at the first end exists, and it is a witness. -/
theorem witness_exists_allB (hδ : 0 < δ) (hInv : Inv cfg) (hph : AllB cfg)
    (hs : IsAwareStep δ act τ cfg cfg') (hng : ¬ Gathered cfg) : ∃ i, Witness cfg i := by
  obtain ⟨j, hj⟩ := (mem_seenSet_iff cfg _).mp (ends_mem cfg).1
  exact ⟨j, (α_witness_allB hph j).mpr (Or.inl hj)⟩

/-- Lemma 12: a witness that did not make the measure drop was idle, no end
robot was active, and the configuration is unchanged. -/
theorem witness_stable_allB (hδ : 0 < δ) (hInv : Inv cfg) (hph : AllB cfg)
    (hs : IsAwareStep δ act τ cfg cfg') {i : Fin n} (hw : Witness cfg i)
    (heq : measure δ cfg' = measure δ cfg) : Witness cfg' i := by
  by_cases h : ∃ j, j ∈ act ∧ ((cfg j).1 = (ends cfg).1 ∨ (cfg j).1 = (ends cfg).2)
  · obtain ⟨j, hj, hend⟩ := h
    exact absurd heq (ne_of_lt (α_allB_lt_of_active_end hδ hInv hph hs hj hend))
  · have hcfg : cfg' = cfg := funext fun j =>
      α_allB_unchanged hInv hph hs j fun hj hend => h ⟨j, hj, hend⟩
    rw [hcfg]
    exact hw

/-- Lemma 12: the activation of a robot at an end makes the measure drop. -/
theorem witness_progress_allB (hδ : 0 < δ) (hInv : Inv cfg) (hph : AllB cfg)
    (hs : IsAwareStep δ act τ cfg cfg') {i : Fin n} (hw : Witness cfg i) (hi : i ∈ act) :
    measure δ cfg' < measure δ cfg :=
  α_allB_lt_of_active_end hδ hInv hph hs hi ((α_witness_allB hph i).mp hw)

end AllBPhase

end MobilityMatters.Variants.Gathering.TwoColourProgram
