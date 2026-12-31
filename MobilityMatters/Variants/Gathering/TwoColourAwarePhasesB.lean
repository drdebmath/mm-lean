module

public import MobilityMatters.Variants.Gathering.TwoColourAwareMeasure
public import MobilityMatters.Variants.Gathering.TwoColourAwareSegment
public import MobilityMatters.Variants.Gathering.TwoColourAwareRules

@[expose] public section

/-!
# Convergence of the local-aware two-colour program: the phases Gathered, one A position, two A positions

Source: Terai2023Gathering, Algorithm 1 (PDF p. 15) and Lemmas 11, 13 and 14
(PDF pp. 18--20), under the **local-aware** reading of
`TwoColourAwareProgram.lean`.  For each of the three phases *gathered*, *one A
position* (`OneA`, the paper's AB*B / BB*A) and *two A positions* (`TwoA`, the
paper's AB*A / ABA) this file proves the five facts the convergence argument
needs about one SSYNC non-rigid round `IsAwareStep δ act τ cfg cfg'`: the
invariant `Inv` is preserved, the lexicographic measure `measure δ` does not
grow, some robot is a `Witness` unless the robots are gathered, an idle witness
is still a witness when the measure did not change, and an active witness
makes the measure drop.  The other three phases are in the companion module
(lane α).

The two-A phase splits on whether every B robot is at the midpoint of the LDS
(`support cfg B = {mid cfg}`).  If not, the A robots stay and the B robots
move to the midpoint (Lemma 11): the measure drops in its `cnt` or `total`
component.  If so, the active A robots turn B and move to the midpoint
(Lemma 13): the configuration becomes two-A again with fewer A robots, one-A
(rank `1 < 2`), gathered, or all-B; in the last case both ends were left and
the LDS shrank by `2δ` (`β_far_round`), which pays for the rank going up.

| Source item | Lean declaration | Status |
|---|---|---|
| gathered robots stay gathered (lines 3, 10, 13, 18) | `gathered_step`, `inv_step_gathered`, `measure_le_gathered` | PROVED |
| Lemma 14: one A position, B robots converge to the A point | `inv_step_oneA`, `measure_le_oneA`, `witness_exists_oneA`, `witness_stable_oneA`, `witness_progress_oneA` | PROVED |
| Lemmas 11, 13: two A positions | `inv_step_twoA`, `measure_le_twoA`, `witness_exists_twoA`, `witness_stable_twoA`, `witness_progress_twoA` | PROVED |
| Lemma 13 (4): the LDS shrinks by `2δ` when both ends are left | `β_far_round` | PROVED |
| the pending distance and the witness in each phase | `pending_oneA`, `witness_oneA`, `pending_twoA`, `witness_twoA` | PROVED |
| monotonicity of `cnt`, `total` under pointwise bounds on `pending` | `β_cnt_le_of_pending_le`, `β_total_le_of_pending_le`, `β_cnt_lt_of_pending`, `β_floor_total_lt_of_pending` | PROVED |
-/

namespace MobilityMatters.Variants.Gathering.TwoColourProgram

open Classical MobilityMatters MobilityMatters.Plane

variable {n : ℕ} [NeZero n]

/-! ## General helpers shared by the phases -/

section Helpers

variable {δ : ℝ} {act : Set (Fin n)} {τ : Fin n → ℝ} {cfg cfg' : Config n}

omit [NeZero n] in
/-- Pending distances are nonnegative (they are distances, minima of distances, or `0`). -/
theorem β_pending_nonneg (cfg : Config n) (i : Fin n) : 0 ≤ pending cfg i := by
  unfold pending
  split_ifs <;> first | exact le_rfl | exact dist_nonneg | exact le_min dist_nonneg dist_nonneg

omit [NeZero n] in
/-- The total pending distance is nonnegative. -/
theorem β_total_nonneg (cfg : Config n) : 0 ≤ total cfg :=
  Finset.sum_nonneg fun i _ => β_pending_nonneg cfg i

omit [NeZero n] in
/-- A robot whose pending distance was `0` cannot have a positive pending distance afterwards
if pending distances did not grow. -/
theorem β_filter_subset_of_pending_le (h : ∀ i, pending cfg' i ≤ pending cfg i) :
    (Finset.univ.filter fun i => pending cfg' i ≠ 0) ⊆
      Finset.univ.filter fun i => pending cfg i ≠ 0 := by
  apply Finset.monotone_filter_right
  intro i _ hi h0
  exact hi (le_antisymm ((h i).trans h0.le) (β_pending_nonneg cfg' i))

omit [NeZero n] in
/-- `cnt` does not grow when no pending distance grows. -/
theorem β_cnt_le_of_pending_le (h : ∀ i, pending cfg' i ≤ pending cfg i) : cnt cfg' ≤ cnt cfg :=
  Finset.card_le_card (β_filter_subset_of_pending_le h)

omit [NeZero n] in
/-- `total` does not grow when no pending distance grows. -/
theorem β_total_le_of_pending_le (h : ∀ i, pending cfg' i ≤ pending cfg i) :
    total cfg' ≤ total cfg :=
  Finset.sum_le_sum fun i _ => h i

omit [NeZero n] in
/-- `⌊total/δ⌋` does not grow when no pending distance grows. -/
theorem β_floor_total_le_of_pending_le (hδ : 0 < δ) (h : ∀ i, pending cfg' i ≤ pending cfg i) :
    ⌊total cfg' / δ⌋₊ ≤ ⌊total cfg / δ⌋₊ :=
  floor_div_le_floor_div hδ (β_total_nonneg cfg') (β_total_le_of_pending_le h)

omit [NeZero n] in
/-- `cnt` drops when no pending distance grows and some robot reached its target. -/
theorem β_cnt_lt_of_pending (h : ∀ i, pending cfg' i ≤ pending cfg i) {j : Fin n}
    (hj' : pending cfg' j = 0) (hj : pending cfg j ≠ 0) : cnt cfg' < cnt cfg := by
  unfold cnt
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset (β_filter_subset_of_pending_le h)]
  exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩,
    fun hm => (Finset.mem_filter.mp hm).2 hj'⟩

omit [NeZero n] in
/-- `⌊total/δ⌋` drops when no pending distance grows and some robot travelled at least `δ`. -/
theorem β_floor_total_lt_of_pending (hδ : 0 < δ) (h : ∀ i, pending cfg' i ≤ pending cfg i)
    {j : Fin n} (hj : pending cfg' j ≤ pending cfg j - δ) :
    ⌊total cfg' / δ⌋₊ < ⌊total cfg / δ⌋₊ := by
  have hsplit' := Finset.add_sum_erase Finset.univ (pending cfg') (Finset.mem_univ j)
  have hsplit := Finset.add_sum_erase Finset.univ (pending cfg) (Finset.mem_univ j)
  have hrest : ∑ x ∈ Finset.univ.erase j, pending cfg' x ≤
      ∑ x ∈ Finset.univ.erase j, pending cfg x :=
    Finset.sum_le_sum fun i _ => h i
  have hrest0 : 0 ≤ ∑ x ∈ Finset.univ.erase j, pending cfg x :=
    Finset.sum_nonneg fun i _ => β_pending_nonneg cfg i
  have hj0 := β_pending_nonneg cfg' j
  have htot : total cfg' ≤ total cfg - δ := by
    unfold total
    linarith
  have hd : δ ≤ total cfg := by
    unfold total
    linarith
  exact floor_div_lt_floor_div hδ hd htot

omit [NeZero n] in
/-- The last two components of the measure, non-strict. -/
theorem β_tail_le (hcnt : cnt cfg' ≤ cnt cfg) (htot : ⌊total cfg' / δ⌋₊ ≤ ⌊total cfg / δ⌋₊) :
    cnt cfg' < cnt cfg ∨ (cnt cfg' = cnt cfg ∧ ⌊total cfg' / δ⌋₊ ≤ ⌊total cfg / δ⌋₊) := by
  rcases lt_or_eq_of_le hcnt with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, htot⟩

omit [NeZero n] in
/-- The last two components of the measure, strict. -/
theorem β_tail_lt (hcnt : cnt cfg' ≤ cnt cfg)
    (h : cnt cfg' < cnt cfg ∨ ⌊total cfg' / δ⌋₊ < ⌊total cfg / δ⌋₊) :
    cnt cfg' < cnt cfg ∨ (cnt cfg' = cnt cfg ∧ ⌊total cfg' / δ⌋₊ < ⌊total cfg / δ⌋₊) := by
  rcases h with h | h
  · exact Or.inl h
  · rcases lt_or_eq_of_le hcnt with h' | h'
    · exact Or.inl h'
    · exact Or.inr ⟨h', h⟩

omit [NeZero n] in
/-- Same rank and number of A robots, no pending distance grows: the measure does not grow. -/
theorem β_measure_le_same (hδ : 0 < δ) (hlen : ⌊ldsLength cfg' / δ⌋₊ ≤ ⌊ldsLength cfg / δ⌋₊)
    (hrank : rank cfg' = rank cfg) (hcA : countA cfg' = countA cfg)
    (hpend : ∀ i, pending cfg' i ≤ pending cfg i) : measure δ cfg' ≤ measure δ cfg :=
  measure_le_of hlen fun _ => Or.inr ⟨hrank, Or.inr ⟨hcA,
    β_tail_le (β_cnt_le_of_pending_le hpend) (β_floor_total_le_of_pending_le hδ hpend)⟩⟩

omit [NeZero n] in
/-- Same rank and number of A robots, no pending distance grows, and one robot reached its
target or travelled at least `δ`: the measure drops. -/
theorem β_measure_lt_same (hδ : 0 < δ) (hlen : ⌊ldsLength cfg' / δ⌋₊ ≤ ⌊ldsLength cfg / δ⌋₊)
    (hrank : rank cfg' = rank cfg) (hcA : countA cfg' = countA cfg)
    (hpend : ∀ i, pending cfg' i ≤ pending cfg i) {j : Fin n}
    (hj : (pending cfg' j = 0 ∧ pending cfg j ≠ 0) ∨ pending cfg' j ≤ pending cfg j - δ) :
    measure δ cfg' < measure δ cfg :=
  measure_lt_of hlen fun _ => Or.inr ⟨hrank, Or.inr ⟨hcA,
    β_tail_lt (β_cnt_le_of_pending_le hpend)
      (hj.elim (fun h => Or.inl (β_cnt_lt_of_pending hpend h.1 h.2))
        (fun h => Or.inr (β_floor_total_lt_of_pending hδ hpend h)))⟩⟩

/-- Reaching the gathered configuration from a configuration of positive rank drops the measure. -/
theorem β_measure_lt_of_gathered (hg' : Gathered cfg') (hr : rank cfg ≠ 0) :
    measure δ cfg' < measure δ cfg := by
  rw [measure_gathered hg']
  refine lt_of_le_of_ne (bot_le_measure δ cfg) fun h => hr ?_
  unfold measure at h
  simp only [toLex_inj, Prod.mk.injEq] at h
  exact h.2.1.symm

omit [NeZero n] in
/-- An unchanged measure of positive rank is not the gathered measure. -/
theorem β_not_gathered_of_measure_eq (heq : measure δ cfg' = measure δ cfg) (hr : rank cfg ≠ 0) :
    ¬ Gathered cfg' := fun hg' => hr (by
  rw [← (measure_eq_iff.mp heq).2.1]
  exact rank_gathered hg')

omit [NeZero n] in
/-- Unchanged colours outside the goal: `countA` is unchanged. -/
theorem β_countA_eq (hng : ¬ Gathered cfg) (hng' : ¬ Gathered cfg')
    (hc : ∀ i, (cfg' i).2 = (cfg i).2) : countA cfg' = countA cfg := by
  unfold countA
  rw [ite_eq_right hng, ite_eq_right hng']
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hc i]

omit [NeZero n] in
/-- No robot turns A and some A robot turns B, outside the goal: `countA` drops. -/
theorem β_countA_lt (hng : ¬ Gathered cfg) (hng' : ¬ Gathered cfg')
    (hc : ∀ i, (cfg' i).2 = A → (cfg i).2 = A) {j : Fin n} (hj : (cfg j).2 = A)
    (hj' : (cfg' j).2 ≠ A) : countA cfg' < countA cfg := by
  unfold countA
  rw [ite_eq_right hng, ite_eq_right hng']
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset (Finset.monotone_filter_right _ fun i _ => hc i)]
  exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩,
    fun hm => hj' (Finset.mem_filter.mp hm).2⟩

/-- Every new occupied position lies in the old LDS. -/
theorem β_seenSet_step_subset (hInv : Inv cfg) (hs : IsAwareStep δ act τ cfg cfg') :
    ∀ x ∈ seenSet cfg', x ∈ segment ℝ (ends cfg).1 (ends cfg).2 := by
  intro x hx
  obtain ⟨i, rfl⟩ := (mem_seenSet_iff cfg' x).mp hx
  exact step_mem_segment hInv hs i

/-- The `⌊dis/δ⌋` component of the measure never grows. -/
theorem β_floor_length_le (hδ : 0 < δ) (hInv : Inv cfg) (hs : IsAwareStep δ act τ cfg cfg') :
    ⌊ldsLength cfg' / δ⌋₊ ≤ ⌊ldsLength cfg / δ⌋₊ :=
  floor_div_le_floor_div hδ (ldsLength_nonneg cfg')
    (ends_of_subset (β_seenSet_step_subset hInv hs)).2

/-- A gathered configuration satisfies the invariant. -/
theorem β_inv_of_gathered (hg : Gathered cfg) : Inv cfg := by
  obtain ⟨g, hg⟩ := hg
  have hS : seenSet cfg = {g} := seenSet_eq_of_gathered hg
  have hp : (ends cfg).1 = g := Finset.mem_singleton.mp (hS ▸ (ends_mem cfg).1)
  have hq : (ends cfg).2 = g := Finset.mem_singleton.mp (hS ▸ (ends_mem cfg).2)
  refine ⟨fun x hx => ?_, Or.inr (Or.inr fun x hx => ?_)⟩
  · rw [hS, Finset.mem_singleton] at hx
    rw [hx, hp, hq]
    exact left_mem_segment ℝ g g
  · have hx' := support_subset_seenSet cfg A hx
    rw [hS, Finset.mem_singleton] at hx'
    rw [hx', hp]
    exact Finset.mem_insert_self _ _

omit [NeZero n] in
/-- The midpoint of a nondegenerate LDS is not an end. -/
theorem β_mid_ne_ends (hne : (ends cfg).1 ≠ (ends cfg).2) :
    mid cfg ≠ (ends cfg).1 ∧ mid cfg ≠ (ends cfg).2 := by
  have hpos : 0 < dist (ends cfg).1 (ends cfg).2 := dist_pos.mpr hne
  constructor
  · intro heq
    have h := dist_midpoint_left (ends cfg).1 (ends cfg).2
    have heq' : Plane.midpoint (ends cfg).1 (ends cfg).2 = (ends cfg).1 := heq
    rw [heq', dist_self] at h
    linarith
  · intro heq
    have h := dist_midpoint_right (ends cfg).1 (ends cfg).2
    have heq' : Plane.midpoint (ends cfg).1 (ends cfg).2 = (ends cfg).2 := heq
    rw [heq', dist_self] at h
    linarith

/-- Lemma 13 (4), the `-2δ` round: every robot is at the midpoint or came from an end by a
non-rigid move towards the midpoint, the ends are distinct and the robots are not gathered
afterwards.  Then every new position is at distance at least `δ` from both old ends, and the
`⌊dis/δ⌋` component of the measure drops. -/
theorem β_far_round (hδ : 0 < δ) (hInv : Inv cfg) (hs : IsAwareStep δ act τ cfg cfg')
    (hmoves : ∀ i, (cfg' i).1 = mid cfg ∨ ∃ x, (x = (ends cfg).1 ∨ x = (ends cfg).2) ∧
      (cfg' i).1 = stopPoint x (mid cfg) (τ i) δ)
    (hne : (ends cfg).1 ≠ (ends cfg).2) (hng : ¬ Gathered cfg') :
    ⌊ldsLength cfg' / δ⌋₊ < ⌊ldsLength cfg / δ⌋₊ := by
  have hsub := β_seenSet_step_subset hInv hs
  have hL : 0 < ldsLength cfg := dist_pos.mpr hne
  have hdx : ∀ x, (x = (ends cfg).1 ∨ x = (ends cfg).2) → dist x (mid cfg) = ldsLength cfg / 2 := by
    rintro x (rfl | rfl)
    · unfold mid ldsLength
      exact dist_midpoint_left _ _
    · unfold mid ldsLength
      exact dist_midpoint_right _ _
  -- some robot is not at the midpoint
  have hnm : ∃ i, (cfg' i).1 ≠ mid cfg := by
    by_contra hcon
    push Not at hcon
    exact hng ⟨mid cfg, hcon⟩
  obtain ⟨i0, hi0⟩ := hnm
  -- hence the LDS is longer than `2δ`
  have h2δ : 2 * δ < ldsLength cfg := by
    rcases hmoves i0 with hm | ⟨x, hx, hx'⟩
    · exact absurd hm hi0
    · rw [hx'] at hi0
      have hprog := (stopPoint_progress hδ hi0).2
      rw [hdx x hx] at hprog
      have hpos : 0 < dist (stopPoint x (mid cfg) (τ i0) δ) (mid cfg) := dist_pos.mpr hi0
      linarith
  -- every new position is far from both ends
  have hmidfar : ∀ e, (e = (ends cfg).1 ∨ e = (ends cfg).2) → δ ≤ dist (mid cfg) e := by
    intro e he
    rw [dist_comm, hdx e he]
    linarith
  have hfar : ∀ y ∈ seenSet cfg', δ ≤ dist y (ends cfg).1 ∧ δ ≤ dist y (ends cfg).2 := by
    intro y hy
    obtain ⟨i, rfl⟩ := (mem_seenSet_iff cfg' y).mp hy
    rcases hmoves i with hm | ⟨x, hx, hx'⟩
    · rw [hm]
      exact ⟨hmidfar _ (Or.inl rfl), hmidfar _ (Or.inr rfl)⟩
    · rw [hx']
      by_cases hreach : stopPoint x (mid cfg) (τ i) δ = mid cfg
      · rw [hreach]
        exact ⟨hmidfar _ (Or.inl rfl), hmidfar _ (Or.inr rfl)⟩
      · have hprog := (stopPoint_progress hδ hreach).1
        have hseg := (segment_dist_le (left_mem_segment ℝ x (mid cfg))
          (stopPoint_mem_segment x (mid cfg) (τ i) δ)).1
        rw [hdx x hx] at hseg
        have key : ∀ z, (z = (ends cfg).1 ∨ z = (ends cfg).2) →
            δ ≤ dist (stopPoint x (mid cfg) (τ i) δ) z := by
          intro z hz
          by_cases hxz : x = z
          · rw [← hxz, dist_comm]
            exact hprog
          · have hxzL : dist x z = ldsLength cfg := by
              unfold ldsLength
              rcases hx with hx | hx <;> rcases hz with hz | hz
              · exact absurd (hx.trans hz.symm) hxz
              · rw [hx, hz]
              · rw [hx, hz]
                exact dist_comm _ _
              · exact absurd (hx.trans hz.symm) hxz
            have htri := dist_triangle x (stopPoint x (mid cfg) (τ i) δ) z
            linarith
        exact ⟨key _ (Or.inl rfl), key _ (Or.inr rfl)⟩
  have hshrink := ldsLength_le_of_far hsub hfar
  exact floor_div_lt_floor_div hδ (by linarith) (by linarith)

end Helpers

/-! ## The gathered phase (rank 0) -/

section PhaseGathered

variable {δ : ℝ} {act : Set (Fin n)} {τ : Fin n → ℝ} {cfg cfg' : Config n}

set_option linter.unusedVariables false in
/-- Gathered: nobody moves (lines 3, 10, 13, 18). -/
theorem gathered_step (hδ : 0 < δ) (hInv : Inv cfg) (hg : Gathered cfg)
    (hs : IsAwareStep δ act τ cfg cfg') : ∀ i, (cfg' i).1 = (cfg i).1 :=
  fun i => step_gathered_pos hInv hs i hg

/-- Gathered robots stay gathered. -/
theorem β_gathered_of_gathered (hδ : 0 < δ) (hInv : Inv cfg) (hg : Gathered cfg)
    (hs : IsAwareStep δ act τ cfg cfg') : Gathered cfg' := by
  obtain ⟨g, hgg⟩ := id hg
  exact ⟨g, fun i => (gathered_step hδ hInv hg hs i).trans (hgg i)⟩

/-- Gathered: the invariant is preserved. -/
theorem inv_step_gathered (hδ : 0 < δ) (hInv : Inv cfg) (hg : Gathered cfg)
    (hs : IsAwareStep δ act τ cfg cfg') : Inv cfg' :=
  β_inv_of_gathered (β_gathered_of_gathered hδ hInv hg hs)

/-- Gathered: the measure does not grow (it stays at the bottom). -/
theorem measure_le_gathered (hδ : 0 < δ) (hInv : Inv cfg) (hg : Gathered cfg)
    (hs : IsAwareStep δ act τ cfg cfg') : measure δ cfg' ≤ measure δ cfg := by
  rw [measure_gathered (β_gathered_of_gathered hδ hInv hg hs)]
  exact bot_le_measure δ cfg

end PhaseGathered

/-! ## One A position (rank 1, Lemma 14) -/

section PhaseOneA

variable {δ : ℝ} {act : Set (Fin n)} {τ : Fin n → ℝ} {cfg cfg' : Config n}

omit [NeZero n] in
/-- With one A position, the pending distance is the distance to the A point. -/
theorem pending_oneA (h : OneA cfg) (i : Fin n) :
    pending cfg i = dist (cfg i).1 (onlyPoint (support cfg A)) := by
  have hA : support cfg A ≠ ∅ := A_ne_empty_of_card le_rfl h.1.ge
  have h2 : (support cfg A).card ≠ 2 := by
    have := h.1
    omega
  unfold pending
  rw [ite_eq_right h.2.1, ite_eq_right hA, ite_eq_right h2]

omit [NeZero n] in
/-- With one A position, the witnesses are the robots not at the A point. -/
theorem witness_oneA (h : OneA cfg) (i : Fin n) :
    Witness cfg i ↔ (cfg i).1 ≠ onlyPoint (support cfg A) := by
  have hA : support cfg A ≠ ∅ := A_ne_empty_of_card le_rfl h.1.ge
  have h2 : (support cfg A).card ≠ 2 := by
    have := h.1
    omega
  unfold Witness
  rw [ite_eq_right h.2.2, ite_eq_right hA, ite_eq_right h.2.1, ite_eq_right h2]

omit [NeZero n] in
/-- One A position, one round: every robot keeps its colour, and every robot's new position
is its non-rigid move towards the A point (A robots are there already and do not move). -/
theorem β_oneA_round (hInv : Inv cfg) (h : OneA cfg) (hs : IsAwareStep δ act τ cfg cfg')
    (i : Fin n) :
    (cfg' i).2 = (cfg i).2 ∧
      (cfg' i).1 = (if i ∈ act then stopPoint (cfg i).1 (onlyPoint (support cfg A)) (τ i) δ
        else (cfg i).1) := by
  by_cases hi : i ∈ act
  · rw [ite_eq_left hi]
    rcases colour_cases (cfg i).2 with hc | hc
    · have heq := step_oneA_A hInv hs i h.1 h.2.1 hi hc
      rw [heq, position_eq_onlyPoint_of_A h.1 hc, stopPoint_self]
      exact ⟨rfl, rfl⟩
    · have heq := step_oneA_B hInv hs i h.1 h.2.1 hi hc
      rw [heq, hc]
      exact ⟨rfl, rfl⟩
  · rw [ite_eq_right hi, step_idle hs i hi]
    exact ⟨rfl, rfl⟩

omit [NeZero n] in
/-- One A position: colours are unchanged. -/
theorem β_oneA_colour (hInv : Inv cfg) (h : OneA cfg) (hs : IsAwareStep δ act τ cfg cfg') :
    ∀ i, (cfg' i).2 = (cfg i).2 := fun i => (β_oneA_round hInv h hs i).1

omit [NeZero n] in
/-- One A position: no robot moves away from the A point. -/
theorem β_oneA_dist_le (hδ : 0 < δ) (hInv : Inv cfg) (h : OneA cfg)
    (hs : IsAwareStep δ act τ cfg cfg') (i : Fin n) :
    dist (cfg' i).1 (onlyPoint (support cfg A)) ≤ dist (cfg i).1 (onlyPoint (support cfg A)) := by
  rw [(β_oneA_round hInv h hs i).2]
  split_ifs
  · exact dist_stopPoint_le hδ
  · exact le_rfl

omit [NeZero n] in
/-- One A position: the A support is unchanged. -/
theorem β_oneA_supportA (hInv : Inv cfg) (h : OneA cfg) (hs : IsAwareStep δ act τ cfg cfg') :
    support cfg' A = {onlyPoint (support cfg A)} := by
  ext x
  rw [mem_support_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨j, hjc, rfl⟩
    rw [(β_oneA_round hInv h hs j).1] at hjc
    have hpos := position_eq_onlyPoint_of_A h.1 hjc
    rw [(β_oneA_round hInv h hs j).2]
    split_ifs
    · rw [hpos, stopPoint_self]
    · exact hpos
  · rintro rfl
    have hmem : onlyPoint (support cfg A) ∈ support cfg A :=
      onlyPoint_mem (Finset.card_pos.mp (by rw [h.1]; exact Nat.one_pos))
    obtain ⟨j, hjc, hjp⟩ := (mem_support_iff cfg A _).mp hmem
    refine ⟨j, by rw [(β_oneA_round hInv h hs j).1]; exact hjc, ?_⟩
    rw [(β_oneA_round hInv h hs j).2]
    split_ifs
    · rw [hjp, stopPoint_self]
    · exact hjp

omit [NeZero n] in
/-- One A position: the A point is unchanged. -/
theorem β_oneA_onlyPoint (hInv : Inv cfg) (h : OneA cfg) (hs : IsAwareStep δ act τ cfg cfg') :
    onlyPoint (support cfg' A) = onlyPoint (support cfg A) := by
  rw [β_oneA_supportA hInv h hs, onlyPoint_singleton]

/-- One A position: the invariant is preserved. -/
theorem β_oneA_inv (hInv : Inv cfg) (h : OneA cfg) (hs : IsAwareStep δ act τ cfg cfg') :
    Inv cfg' := by
  have hsub := β_seenSet_step_subset hInv hs
  refine ⟨(ends_of_subset hsub).1, Or.inr (Or.inr ?_)⟩
  have hmem : onlyPoint (support cfg A) ∈ seenSet cfg' := by
    have hm : onlyPoint (support cfg A) ∈ support cfg' A := by
      rw [β_oneA_supportA hInv h hs]
      exact Finset.mem_singleton_self _
    exact support_subset_seenSet cfg' A hm
  have hend := end_of_subset_mem hsub (onlyPoint_A_eq_end hInv h.1 h.2.1) hmem
  rw [β_oneA_supportA hInv h hs]
  intro x hx
  rw [Finset.mem_singleton] at hx
  rw [hx]
  rcases hend with he | he
  · rw [he]
    exact Finset.mem_insert_self _ _
  · rw [he]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

omit [NeZero n] in
/-- One A position: unless gathered, the next configuration has one A position. -/
theorem β_oneA_next (hInv : Inv cfg) (h : OneA cfg) (hs : IsAwareStep δ act τ cfg cfg')
    (hng' : ¬ Gathered cfg') : OneA cfg' := by
  refine ⟨by rw [β_oneA_supportA hInv h hs, Finset.card_singleton], ?_, hng'⟩
  intro hB'
  apply hng'
  refine ⟨onlyPoint (support cfg A), fun i => ?_⟩
  rcases colour_cases (cfg' i).2 with hc | hc
  · exact position_eq_of_A (β_oneA_supportA hInv h hs) i hc
  · exfalso
    have hm : (cfg' i).1 ∈ support cfg' B := (mem_support_iff cfg' B _).mpr ⟨i, hc, rfl⟩
    rw [hB'] at hm
    exact Finset.notMem_empty _ hm

omit [NeZero n] in
/-- One A position: no pending distance grows. -/
theorem β_oneA_pending_le (hδ : 0 < δ) (hInv : Inv cfg) (h : OneA cfg)
    (hs : IsAwareStep δ act τ cfg cfg') (h' : OneA cfg') (j : Fin n) :
    pending cfg' j ≤ pending cfg j := by
  rw [pending_oneA h', pending_oneA h, β_oneA_onlyPoint hInv h hs]
  exact β_oneA_dist_le hδ hInv h hs j

set_option linter.unusedVariables false in
/-- One A position: the invariant is preserved. -/
theorem inv_step_oneA (hδ : 0 < δ) (hInv : Inv cfg) (hph : OneA cfg)
    (hs : IsAwareStep δ act τ cfg cfg') : Inv cfg' :=
  β_oneA_inv hInv hph hs

/-- One A position: the measure does not grow. -/
theorem measure_le_oneA (hδ : 0 < δ) (hInv : Inv cfg) (hph : OneA cfg)
    (hs : IsAwareStep δ act τ cfg cfg') : measure δ cfg' ≤ measure δ cfg := by
  by_cases hg' : Gathered cfg'
  · rw [measure_gathered hg']
    exact bot_le_measure δ cfg
  · have h' := β_oneA_next hInv hph hs hg'
    exact β_measure_le_same hδ (β_floor_length_le hδ hInv hs)
      (by rw [rank_oneA h', rank_oneA hph])
      (β_countA_eq hph.2.2 hg' (β_oneA_colour hInv hph hs))
      (β_oneA_pending_le hδ hInv hph hs h')

omit [NeZero n] in
set_option linter.unusedVariables false in
/-- One A position: some robot is not at the A point. -/
theorem witness_exists_oneA (hδ : 0 < δ) (hInv : Inv cfg) (hph : OneA cfg)
    (hs : IsAwareStep δ act τ cfg cfg') (hng : ¬ Gathered cfg) : ∃ i, Witness cfg i := by
  by_contra hcon
  push Not at hcon
  apply hng
  refine ⟨onlyPoint (support cfg A), fun i => ?_⟩
  have hi := hcon i
  rw [witness_oneA hph i] at hi
  exact not_ne_iff.mp hi

/-- One A position: an active robot not at the A point makes the measure drop. -/
theorem witness_progress_oneA (hδ : 0 < δ) (hInv : Inv cfg) (hph : OneA cfg)
    (hs : IsAwareStep δ act τ cfg cfg') {i : Fin n} (hw : Witness cfg i) (hi : i ∈ act) :
    measure δ cfg' < measure δ cfg := by
  rw [witness_oneA hph i] at hw
  by_cases hg' : Gathered cfg'
  · exact β_measure_lt_of_gathered hg' (by rw [rank_oneA hph]; exact one_ne_zero)
  · have h' := β_oneA_next hInv hph hs hg'
    have hpos := (β_oneA_round hInv hph hs i).2
    rw [ite_eq_left hi] at hpos
    refine β_measure_lt_same hδ (β_floor_length_le hδ hInv hs)
      (by rw [rank_oneA h', rank_oneA hph])
      (β_countA_eq hph.2.2 hg' (β_oneA_colour hInv hph hs))
      (β_oneA_pending_le hδ hInv hph hs h') (j := i) ?_
    rw [pending_oneA h', pending_oneA hph, β_oneA_onlyPoint hInv hph hs, hpos]
    by_cases hreach : stopPoint (cfg i).1 (onlyPoint (support cfg A)) (τ i) δ =
        onlyPoint (support cfg A)
    · left
      rw [hreach, dist_self]
      exact ⟨rfl, dist_ne_zero.mpr hw⟩
    · right
      exact (stopPoint_progress hδ hreach).2

/-- One A position: an idle witness is still a witness when the measure did not change. -/
theorem witness_stable_oneA (hδ : 0 < δ) (hInv : Inv cfg) (hph : OneA cfg)
    (hs : IsAwareStep δ act τ cfg cfg') {i : Fin n} (hw : Witness cfg i)
    (heq : measure δ cfg' = measure δ cfg) : Witness cfg' i := by
  have hi : i ∉ act := fun hi =>
    absurd heq (ne_of_lt (witness_progress_oneA hδ hInv hph hs hw hi))
  have hng' := β_not_gathered_of_measure_eq heq (by rw [rank_oneA hph]; exact one_ne_zero)
  have h' := β_oneA_next hInv hph hs hng'
  rw [witness_oneA h' i, β_oneA_onlyPoint hInv hph hs, step_idle hs i hi]
  exact (witness_oneA hph i).mp hw

end PhaseOneA

/-! ## Two A positions (rank 2, Lemmas 11 and 13) -/

section PhaseTwoA

variable {δ : ℝ} {act : Set (Fin n)} {τ : Fin n → ℝ} {cfg cfg' : Config n}

omit [NeZero n] in
/-- With two A positions, the pending distance of a B robot is its distance to the midpoint,
and an A robot has none. -/
theorem pending_twoA (h : TwoA cfg) (i : Fin n) :
    pending cfg i = if (cfg i).2 = B then dist (cfg i).1 (mid cfg) else 0 := by
  have hA : support cfg A ≠ ∅ := A_ne_empty_of_card (by norm_num) h.1.ge
  unfold pending
  rw [ite_eq_right h.2, ite_eq_right hA, ite_eq_left h.1]

/-- With two A positions, the witnesses are the A robots when every B robot is at the
midpoint, and otherwise the B robots not at the midpoint. -/
theorem witness_twoA (h : TwoA cfg) (i : Fin n) :
    Witness cfg i ↔ (if support cfg B = {mid cfg} then (cfg i).2 = A
      else ((cfg i).2 = B ∧ (cfg i).1 ≠ mid cfg)) := by
  have hA : support cfg A ≠ ∅ := A_ne_empty_of_card (by norm_num) h.1.ge
  have hng := not_gathered_of_two_le A h.1.ge
  unfold Witness
  rw [ite_eq_right hng, ite_eq_right hA, ite_eq_right h.2, ite_eq_left h.1]

omit [NeZero n] in
/-- Two A positions: the A positions are the two ends, which are distinct. -/
theorem β_twoA_ends (hInv : Inv cfg) (h : TwoA cfg) :
    support cfg A = {(ends cfg).1, (ends cfg).2} ∧ (ends cfg).1 ≠ (ends cfg).2 :=
  support_A_eq_ends hInv h.1 h.2

omit [NeZero n] in
/-- Two A positions: every A robot is at an end. -/
theorem β_twoA_A_pos (hInv : Inv cfg) (h : TwoA cfg) {i : Fin n} (hi : (cfg i).2 = A) :
    (cfg i).1 = (ends cfg).1 ∨ (cfg i).1 = (ends cfg).2 := by
  have hm : (cfg i).1 ∈ support cfg A := (mem_support_iff cfg A _).mpr ⟨i, hi, rfl⟩
  rw [(β_twoA_ends hInv h).1] at hm
  simpa [Finset.mem_insert, Finset.mem_singleton] using hm

/-! ### Some B robot off the midpoint (Lemma 11): the A robots stay -/

/-- Two A positions, some B robot off the midpoint, one round: colours are unchanged, A robots
do not change, B robots move towards the midpoint. -/
theorem β_twoA1_round (hInv : Inv cfg) (h : TwoA cfg) (hBm : support cfg B ≠ {mid cfg})
    (hs : IsAwareStep δ act τ cfg cfg') (i : Fin n) :
    (cfg' i).2 = (cfg i).2 ∧
      ((cfg i).2 = A → cfg' i = cfg i) ∧
      ((cfg i).2 = B → (cfg' i).1 =
        (if i ∈ act then stopPoint (cfg i).1 (mid cfg) (τ i) δ else (cfg i).1)) := by
  have hAB : A ≠ B := by decide
  by_cases hi : i ∈ act
  · rcases colour_cases (cfg i).2 with hc | hc
    · have heq := step_twoA_A_stay hInv hs i h.1 h.2 hBm hi hc
      refine ⟨by rw [heq], fun _ => heq, fun hB => ?_⟩
      rw [hc] at hB
      exact absurd hB hAB
    · have heq := step_twoA_B hInv hs i h.1 h.2 hi hc
      refine ⟨by rw [heq, hc], fun hA => ?_, fun _ => by rw [heq, ite_eq_left hi]⟩
      rw [hc] at hA
      exact absurd hA.symm hAB
  · have heq := step_idle hs i hi
    exact ⟨by rw [heq], fun _ => heq, fun _ => by rw [heq, ite_eq_right hi]⟩

/-- Two A positions, some B robot off the midpoint: the A support is unchanged. -/
theorem β_twoA1_supportA (hInv : Inv cfg) (h : TwoA cfg) (hBm : support cfg B ≠ {mid cfg})
    (hs : IsAwareStep δ act τ cfg cfg') : support cfg' A = support cfg A := by
  ext x
  rw [mem_support_iff, mem_support_iff]
  constructor
  · rintro ⟨j, hjc, rfl⟩
    rw [(β_twoA1_round hInv h hBm hs j).1] at hjc
    rw [(β_twoA1_round hInv h hBm hs j).2.1 hjc]
    exact ⟨j, hjc, rfl⟩
  · rintro ⟨j, hjc, rfl⟩
    refine ⟨j, by rw [(β_twoA1_round hInv h hBm hs j).1]; exact hjc, ?_⟩
    rw [(β_twoA1_round hInv h hBm hs j).2.1 hjc]

/-- Two A positions, some B robot off the midpoint: some B robot remains. -/
theorem β_twoA1_supportB_ne (hInv : Inv cfg) (h : TwoA cfg) (hBm : support cfg B ≠ {mid cfg})
    (hs : IsAwareStep δ act τ cfg cfg') : support cfg' B ≠ ∅ := by
  obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr h.2
  obtain ⟨j, hjc, -⟩ := (mem_support_iff cfg B x).mp hx
  exact Finset.ne_empty_of_mem ((mem_support_iff cfg' B _).mpr
    ⟨j, by rw [(β_twoA1_round hInv h hBm hs j).1]; exact hjc, rfl⟩)

/-- Two A positions, some B robot off the midpoint: the next configuration has two A positions. -/
theorem β_twoA1_next (hInv : Inv cfg) (h : TwoA cfg) (hBm : support cfg B ≠ {mid cfg})
    (hs : IsAwareStep δ act τ cfg cfg') : TwoA cfg' :=
  ⟨by rw [β_twoA1_supportA hInv h hBm hs]; exact h.1, β_twoA1_supportB_ne hInv h hBm hs⟩

/-- Two A positions, some B robot off the midpoint: both ends stay occupied. -/
theorem β_twoA1_ends_mem (hInv : Inv cfg) (h : TwoA cfg) (hBm : support cfg B ≠ {mid cfg})
    (hs : IsAwareStep δ act τ cfg cfg') :
    (ends cfg).1 ∈ seenSet cfg' ∧ (ends cfg).2 ∈ seenSet cfg' := by
  have hsub : support cfg A ⊆ seenSet cfg' := by
    rw [← β_twoA1_supportA hInv h hBm hs]
    exact support_subset_seenSet cfg' A
  rw [(β_twoA_ends hInv h).1] at hsub
  exact ⟨hsub (Finset.mem_insert_self _ _),
    hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩

/-- Two A positions, some B robot off the midpoint: same LDS, midpoint and length. -/
theorem β_twoA1_same (hInv : Inv cfg) (h : TwoA cfg) (hBm : support cfg B ≠ {mid cfg})
    (hs : IsAwareStep δ act τ cfg cfg') :
    ({(ends cfg').1, (ends cfg').2} : Finset P) = {(ends cfg).1, (ends cfg).2} ∧
      mid cfg' = mid cfg ∧ ldsLength cfg' = ldsLength cfg :=
  ends_of_subset_both (β_seenSet_step_subset hInv hs) (β_twoA_ends hInv h).2
    (β_twoA1_ends_mem hInv h hBm hs).1 (β_twoA1_ends_mem hInv h hBm hs).2

/-- Two A positions, some B robot off the midpoint: the invariant is preserved. -/
theorem β_twoA1_inv (hInv : Inv cfg) (h : TwoA cfg) (hBm : support cfg B ≠ {mid cfg})
    (hs : IsAwareStep δ act τ cfg cfg') : Inv cfg' := by
  refine ⟨(ends_of_subset (β_seenSet_step_subset hInv hs)).1, Or.inr (Or.inr ?_)⟩
  have heq : support cfg' A = {(ends cfg').1, (ends cfg').2} := by
    rw [β_twoA1_supportA hInv h hBm hs, (β_twoA_ends hInv h).1, (β_twoA1_same hInv h hBm hs).1]
  intro x hx
  rwa [heq] at hx

/-- Two A positions, some B robot off the midpoint: no pending distance grows. -/
theorem β_twoA1_pending_le (hδ : 0 < δ) (hInv : Inv cfg) (h : TwoA cfg)
    (hBm : support cfg B ≠ {mid cfg}) (hs : IsAwareStep δ act τ cfg cfg') (j : Fin n) :
    pending cfg' j ≤ pending cfg j := by
  have h' := β_twoA1_next hInv h hBm hs
  rw [pending_twoA h', pending_twoA h, (β_twoA1_same hInv h hBm hs).2.1,
    (β_twoA1_round hInv h hBm hs j).1]
  split_ifs with hc
  · rw [(β_twoA1_round hInv h hBm hs j).2.2 hc]
    split_ifs
    · exact dist_stopPoint_le hδ
    · exact le_rfl
  · exact le_rfl

/-- Two A positions, some B robot off the midpoint: the measure does not grow. -/
theorem β_twoA1_measure_le (hδ : 0 < δ) (hInv : Inv cfg) (h : TwoA cfg)
    (hBm : support cfg B ≠ {mid cfg}) (hs : IsAwareStep δ act τ cfg cfg') :
    measure δ cfg' ≤ measure δ cfg :=
  β_measure_le_same hδ (β_floor_length_le hδ hInv hs)
    (by rw [rank_twoA (β_twoA1_next hInv h hBm hs), rank_twoA h])
    (β_countA_eq (not_gathered_of_two_le A h.1.ge)
      (not_gathered_of_two_le A (β_twoA1_next hInv h hBm hs).1.ge)
      (fun i => (β_twoA1_round hInv h hBm hs i).1))
    (β_twoA1_pending_le hδ hInv h hBm hs)

/-- Two A positions, some B robot off the midpoint: a B robot off the midpoint exists. -/
theorem β_twoA1_witness_exists (h : TwoA cfg) (hBm : support cfg B ≠ {mid cfg}) :
    ∃ i, Witness cfg i := by
  have hex : ∃ x ∈ support cfg B, x ≠ mid cfg := by
    by_contra hcon
    push Not at hcon
    exact hBm (Finset.eq_singleton_iff_nonempty_unique_mem.mpr
      ⟨Finset.nonempty_iff_ne_empty.mpr h.2, hcon⟩)
  obtain ⟨x, hx, hxm⟩ := hex
  obtain ⟨j, hjc, rfl⟩ := (mem_support_iff cfg B x).mp hx
  refine ⟨j, ?_⟩
  rw [witness_twoA h j, ite_eq_right hBm]
  exact ⟨hjc, hxm⟩

/-- Two A positions, some B robot off the midpoint: an active B robot off the midpoint makes
the measure drop. -/
theorem β_twoA1_witness_progress (hδ : 0 < δ) (hInv : Inv cfg) (h : TwoA cfg)
    (hBm : support cfg B ≠ {mid cfg}) (hs : IsAwareStep δ act τ cfg cfg') {i : Fin n}
    (hw : Witness cfg i) (hi : i ∈ act) : measure δ cfg' < measure δ cfg := by
  rw [witness_twoA h i, ite_eq_right hBm] at hw
  obtain ⟨hc, hm⟩ := hw
  have h' := β_twoA1_next hInv h hBm hs
  have hpos := (β_twoA1_round hInv h hBm hs i).2.2 hc
  rw [ite_eq_left hi] at hpos
  refine β_measure_lt_same hδ (β_floor_length_le hδ hInv hs)
    (by rw [rank_twoA h', rank_twoA h])
    (β_countA_eq (not_gathered_of_two_le A h.1.ge) (not_gathered_of_two_le A h'.1.ge)
      (fun j => (β_twoA1_round hInv h hBm hs j).1))
    (β_twoA1_pending_le hδ hInv h hBm hs) (j := i) ?_
  rw [pending_twoA h', pending_twoA h, (β_twoA1_same hInv h hBm hs).2.1,
    (β_twoA1_round hInv h hBm hs i).1]
  simp only [ite_eq_left hc]
  rw [hpos]
  by_cases hreach : stopPoint (cfg i).1 (mid cfg) (τ i) δ = mid cfg
  · left
    rw [hreach, dist_self]
    exact ⟨rfl, dist_ne_zero.mpr hm⟩
  · right
    exact (stopPoint_progress hδ hreach).2

/-- Two A positions, some B robot off the midpoint: an idle witness is still a witness when
the measure did not change. -/
theorem β_twoA1_witness_stable (hδ : 0 < δ) (hInv : Inv cfg) (h : TwoA cfg)
    (hBm : support cfg B ≠ {mid cfg}) (hs : IsAwareStep δ act τ cfg cfg') {i : Fin n}
    (hw : Witness cfg i) (heq : measure δ cfg' = measure δ cfg) : Witness cfg' i := by
  have hi : i ∉ act := fun hi =>
    absurd heq (ne_of_lt (β_twoA1_witness_progress hδ hInv h hBm hs hw hi))
  have h' := β_twoA1_next hInv h hBm hs
  rw [witness_twoA h i, ite_eq_right hBm] at hw
  have hidle := step_idle hs i hi
  have hBm' : support cfg' B ≠ {mid cfg'} := by
    intro hB'
    have hm : (cfg' i).1 ∈ support cfg' B :=
      (mem_support_iff cfg' B _).mpr ⟨i, by rw [hidle]; exact hw.1, rfl⟩
    rw [hB', Finset.mem_singleton, hidle, (β_twoA1_same hInv h hBm hs).2.1] at hm
    exact hw.2 hm
  rw [witness_twoA h' i, ite_eq_right hBm', hidle, (β_twoA1_same hInv h hBm hs).2.1]
  exact hw

/-! ### Every B robot at the midpoint (Lemma 13): the active A robots turn B and move -/

omit [NeZero n] in
/-- Every B robot at the midpoint: a B robot is at the midpoint. -/
theorem β_twoA2_B_pos (hBm : support cfg B = {mid cfg}) {i : Fin n} (hi : (cfg i).2 = B) :
    (cfg i).1 = mid cfg := by
  have hm : (cfg i).1 ∈ support cfg B := (mem_support_iff cfg B _).mpr ⟨i, hi, rfl⟩
  rw [hBm] at hm
  exact Finset.mem_singleton.mp hm

/-- Two A positions, every B robot at the midpoint, one round: B robots do not change, idle A
robots do not change, active A robots turn B and move towards the midpoint. -/
theorem β_twoA2_round (hInv : Inv cfg) (h : TwoA cfg) (hBm : support cfg B = {mid cfg})
    (hs : IsAwareStep δ act τ cfg cfg') (i : Fin n) :
    ((cfg i).2 = B → cfg' i = cfg i) ∧
      ((cfg i).2 = A → i ∉ act → cfg' i = cfg i) ∧
      ((cfg i).2 = A → i ∈ act → cfg' i = (stopPoint (cfg i).1 (mid cfg) (τ i) δ, B)) := by
  refine ⟨fun hc => ?_, fun _ hi => step_idle hs i hi,
    fun hc hi => step_twoA_A_mid hInv hs i h.1 hBm hi hc⟩
  by_cases hi : i ∈ act
  · rw [step_twoA_B hInv hs i h.1 h.2 hi hc, β_twoA2_B_pos hBm hc, stopPoint_self]
    exact Prod.ext (β_twoA2_B_pos hBm hc).symm hc.symm
  · exact step_idle hs i hi

/-- Two A positions, every B robot at the midpoint: a robot that is A afterwards was an idle
A robot. -/
theorem β_twoA2_colour_A (hInv : Inv cfg) (h : TwoA cfg) (hBm : support cfg B = {mid cfg})
    (hs : IsAwareStep δ act τ cfg cfg') {i : Fin n} (hc' : (cfg' i).2 = A) :
    (cfg i).2 = A ∧ i ∉ act ∧ cfg' i = cfg i := by
  have hAB : A ≠ B := by decide
  rcases colour_cases (cfg i).2 with hc | hc
  · by_cases hi : i ∈ act
    · exfalso
      rw [(β_twoA2_round hInv h hBm hs i).2.2 hc hi] at hc'
      exact hAB hc'.symm
    · exact ⟨hc, hi, (β_twoA2_round hInv h hBm hs i).2.1 hc hi⟩
  · exfalso
    rw [(β_twoA2_round hInv h hBm hs i).1 hc, hc] at hc'
    exact hAB hc'.symm

/-- Two A positions, every B robot at the midpoint: the A support does not grow. -/
theorem β_twoA2_supportA_sub (hInv : Inv cfg) (h : TwoA cfg) (hBm : support cfg B = {mid cfg})
    (hs : IsAwareStep δ act τ cfg cfg') : support cfg' A ⊆ support cfg A := by
  intro x hx
  obtain ⟨j, hjc, rfl⟩ := (mem_support_iff cfg' A x).mp hx
  obtain ⟨hc, -, heq⟩ := β_twoA2_colour_A hInv h hBm hs hjc
  rw [heq]
  exact (mem_support_iff cfg A _).mpr ⟨j, hc, rfl⟩

/-- Two A positions, every B robot at the midpoint: the midpoint stays a B position. -/
theorem β_twoA2_mid_mem (hInv : Inv cfg) (h : TwoA cfg) (hBm : support cfg B = {mid cfg})
    (hs : IsAwareStep δ act τ cfg cfg') : mid cfg ∈ support cfg' B := by
  have hm : mid cfg ∈ support cfg B := by
    rw [hBm]
    exact Finset.mem_singleton_self _
  obtain ⟨j, hjc, hjp⟩ := (mem_support_iff cfg B _).mp hm
  have heq := (β_twoA2_round hInv h hBm hs j).1 hjc
  exact (mem_support_iff cfg' B _).mpr ⟨j, by rw [heq]; exact hjc, by rw [heq]; exact hjp⟩

/-- Two A positions, every B robot at the midpoint: the invariant is preserved. -/
theorem β_twoA2_inv (hInv : Inv cfg) (h : TwoA cfg) (hBm : support cfg B = {mid cfg})
    (hs : IsAwareStep δ act τ cfg cfg') : Inv cfg' := by
  have hsub := β_seenSet_step_subset hInv hs
  refine ⟨(ends_of_subset hsub).1, Or.inr (Or.inr fun x hx => ?_)⟩
  have hxA := β_twoA2_supportA_sub hInv h hBm hs hx
  rw [(β_twoA_ends hInv h).1] at hxA
  have hxe : x = (ends cfg).1 ∨ x = (ends cfg).2 := by
    simpa [Finset.mem_insert, Finset.mem_singleton] using hxA
  rcases end_of_subset_mem hsub hxe (support_subset_seenSet cfg' A hx) with he | he
  · rw [he]
    exact Finset.mem_insert_self _ _
  · rw [he]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

/-- Two A positions, every B robot at the midpoint, no active A robot: nothing changes. -/
theorem β_twoA2_eq (hInv : Inv cfg) (h : TwoA cfg) (hBm : support cfg B = {mid cfg})
    (hs : IsAwareStep δ act τ cfg cfg') (hnone : ¬ ∃ j, j ∈ act ∧ (cfg j).2 = A) :
    cfg' = cfg := by
  funext i
  rcases colour_cases (cfg i).2 with hc | hc
  · have hi : i ∉ act := fun hi => hnone ⟨i, hi, hc⟩
    exact (β_twoA2_round hInv h hBm hs i).2.1 hc hi
  · exact (β_twoA2_round hInv h hBm hs i).1 hc

/-- Two A positions, every B robot at the midpoint, some active A robot: the measure drops.
Four outcomes: gathered (bottom); two A positions again with fewer A robots; one A position
(rank `1 < 2`); all B (rank `4 > 2`), which is the `-2δ` round, both ends having been left. -/
theorem β_twoA2_progress (hδ : 0 < δ) (hInv : Inv cfg) (h : TwoA cfg)
    (hBm : support cfg B = {mid cfg}) (hs : IsAwareStep δ act τ cfg cfg')
    (hex : ∃ j, j ∈ act ∧ (cfg j).2 = A) : measure δ cfg' < measure δ cfg := by
  obtain ⟨j0, hj0a, hj0c⟩ := hex
  have hj0 := (β_twoA2_round hInv h hBm hs j0).2.2 hj0c hj0a
  have hj0B : (cfg' j0).2 ≠ A := by
    rw [hj0]
    exact (by decide : B ≠ A)
  have hng := not_gathered_of_two_le A h.1.ge
  have hr2 : rank cfg = 2 := rank_twoA h
  by_cases hg' : Gathered cfg'
  · exact β_measure_lt_of_gathered hg' (by rw [hr2]; norm_num)
  have hlen := β_floor_length_le hδ hInv hs
  have hsubA := β_twoA2_supportA_sub hInv h hBm hs
  have hcard : (support cfg' A).card ≤ 2 := (Finset.card_le_card hsubA).trans h.1.le
  have hB' : support cfg' B ≠ ∅ := Finset.ne_empty_of_mem (β_twoA2_mid_mem hInv h hBm hs)
  by_cases h2 : (support cfg' A).card = 2
  · -- two A positions again: an A robot turned B
    have h' : TwoA cfg' := ⟨h2, hB'⟩
    exact measure_lt_of hlen fun _ => Or.inr ⟨by rw [rank_twoA h', hr2],
      Or.inl (β_countA_lt hng hg' (fun i hc' => (β_twoA2_colour_A hInv h hBm hs hc').1) hj0c hj0B)⟩
  by_cases h1 : (support cfg' A).card = 1
  · -- one A position: the rank drops
    have h' : OneA cfg' := ⟨h1, hB', hg'⟩
    exact measure_lt_of hlen fun _ => Or.inl (by rw [rank_oneA h', hr2]; norm_num)
  · -- no A position: both ends were left, the LDS shrank by `2δ`
    have hA' : support cfg' A = ∅ := Finset.card_eq_zero.mp (by omega)
    have hmoves : ∀ i, (cfg' i).1 = mid cfg ∨ ∃ x, (x = (ends cfg).1 ∨ x = (ends cfg).2) ∧
        (cfg' i).1 = stopPoint x (mid cfg) (τ i) δ := by
      intro i
      rcases colour_cases (cfg i).2 with hc | hc
      · by_cases hi : i ∈ act
        · right
          refine ⟨(cfg i).1, β_twoA_A_pos hInv h hc, ?_⟩
          rw [(β_twoA2_round hInv h hBm hs i).2.2 hc hi]
        · exfalso
          have heq := (β_twoA2_round hInv h hBm hs i).2.1 hc hi
          have hm : (cfg' i).1 ∈ support cfg' A :=
            (mem_support_iff cfg' A _).mpr ⟨i, by rw [heq]; exact hc, rfl⟩
          rw [hA'] at hm
          exact Finset.notMem_empty _ hm
      · left
        rw [(β_twoA2_round hInv h hBm hs i).1 hc]
        exact β_twoA2_B_pos hBm hc
    have hfar := β_far_round hδ hInv hs hmoves (β_twoA_ends hInv h).2 hg'
    exact measure_lt_of hlen fun heq => absurd heq (ne_of_lt hfar)

/-! ### The five facts for two A positions -/

set_option linter.unusedVariables false in
/-- Two A positions: the invariant is preserved. -/
theorem inv_step_twoA (hδ : 0 < δ) (hInv : Inv cfg) (hph : TwoA cfg)
    (hs : IsAwareStep δ act τ cfg cfg') : Inv cfg' := by
  by_cases hBm : support cfg B = {mid cfg}
  · exact β_twoA2_inv hInv hph hBm hs
  · exact β_twoA1_inv hInv hph hBm hs

/-- Two A positions: the measure does not grow. -/
theorem measure_le_twoA (hδ : 0 < δ) (hInv : Inv cfg) (hph : TwoA cfg)
    (hs : IsAwareStep δ act τ cfg cfg') : measure δ cfg' ≤ measure δ cfg := by
  by_cases hBm : support cfg B = {mid cfg}
  · by_cases hex : ∃ j, j ∈ act ∧ (cfg j).2 = A
    · exact (β_twoA2_progress hδ hInv hph hBm hs hex).le
    · rw [β_twoA2_eq hInv hph hBm hs hex]
  · exact β_twoA1_measure_le hδ hInv hph hBm hs

set_option linter.unusedVariables false in
/-- Two A positions: a witness exists (an A robot, or a B robot off the midpoint). -/
theorem witness_exists_twoA (hδ : 0 < δ) (hInv : Inv cfg) (hph : TwoA cfg)
    (hs : IsAwareStep δ act τ cfg cfg') (hng : ¬ Gathered cfg) : ∃ i, Witness cfg i := by
  by_cases hBm : support cfg B = {mid cfg}
  · have hA : support cfg A ≠ ∅ := A_ne_empty_of_card (by norm_num) hph.1.ge
    obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hA
    obtain ⟨j, hjc, -⟩ := (mem_support_iff cfg A x).mp hx
    refine ⟨j, ?_⟩
    rw [witness_twoA hph j, ite_eq_left hBm]
    exact hjc
  · exact β_twoA1_witness_exists hph hBm

/-- Two A positions: an active witness makes the measure drop. -/
theorem witness_progress_twoA (hδ : 0 < δ) (hInv : Inv cfg) (hph : TwoA cfg)
    (hs : IsAwareStep δ act τ cfg cfg') {i : Fin n} (hw : Witness cfg i) (hi : i ∈ act) :
    measure δ cfg' < measure δ cfg := by
  by_cases hBm : support cfg B = {mid cfg}
  · have hwA : (cfg i).2 = A := by
      have hw' := (witness_twoA hph i).mp hw
      rwa [ite_eq_left hBm] at hw'
    exact β_twoA2_progress hδ hInv hph hBm hs ⟨i, hi, hwA⟩
  · exact β_twoA1_witness_progress hδ hInv hph hBm hs hw hi

/-- Two A positions: an idle witness is still a witness when the measure did not change. -/
theorem witness_stable_twoA (hδ : 0 < δ) (hInv : Inv cfg) (hph : TwoA cfg)
    (hs : IsAwareStep δ act τ cfg cfg') {i : Fin n} (hw : Witness cfg i)
    (heq : measure δ cfg' = measure δ cfg) : Witness cfg' i := by
  by_cases hBm : support cfg B = {mid cfg}
  · have hnone : ¬ ∃ j, j ∈ act ∧ (cfg j).2 = A := fun hex =>
      absurd heq (ne_of_lt (β_twoA2_progress hδ hInv hph hBm hs hex))
    rw [β_twoA2_eq hInv hph hBm hs hnone]
    exact hw
  · exact β_twoA1_witness_stable hδ hInv hph hBm hs hw heq

end PhaseTwoA

end MobilityMatters.Variants.Gathering.TwoColourProgram
