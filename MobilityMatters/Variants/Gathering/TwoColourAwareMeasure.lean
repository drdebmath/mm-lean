module

public import MobilityMatters.Variants.Gathering.TwoColourAwareProgram

@[expose] public section

/-!
# The phases and the measure of the local-aware two-colour program

Source: Terai2023Gathering, Figure 3 and Lemmas 9--14 (PDF pp. 16--20).  This
file names the phases (the paper's colour-configurations), evaluates the rank
and the pending distances in each phase, and provides the comparison helpers
for the lexicographic measure `measure`.  No round is analysed here.

| Source item | Lean declaration | Status |
|---|---|---|
| colour-configurations AA*A/AAA, AA, BB*B/BBB, AB*B/BB*A, AB*A/ABA | `AllA3`, `PhaseAA`, `AllB`, `OneA`, `TwoA` | DEFINED |
| the phases are exhaustive under the invariant | `phase_cases` | PROVED |
| the rank of each phase | `rank_gathered`, `rank_allA3`, `rank_AA`, `rank_allB`, `rank_oneA`, `rank_twoA` | PROVED |
| the measure of a gathered configuration is the least | `measure_gathered`, `bot_le_measure` | PROVED |
| lexicographic comparison by components | `measure_le_of`, `measure_lt_of` | PROVED |
-/

namespace MobilityMatters.Variants.Gathering.TwoColourProgram

open Classical MobilityMatters MobilityMatters.Plane

variable {n : ℕ}

/-! ## The phases -/

/-- All robots A, three or more occupied positions (AA*A, AAA). -/
def AllA3 (cfg : Config n) : Prop := support cfg B = ∅ ∧ 3 ≤ (support cfg A).card

/-- All robots A at exactly two positions (AA). -/
def PhaseAA (cfg : Config n) : Prop := support cfg B = ∅ ∧ (support cfg A).card = 2

/-- All robots B, not gathered (BB*B, BBB, BB). -/
def AllB (cfg : Config n) : Prop := support cfg A = ∅ ∧ ¬ Gathered cfg

/-- One A position and some B robot, not gathered (AB*B, ABB, BB*A, BBA). -/
def OneA (cfg : Config n) : Prop :=
  (support cfg A).card = 1 ∧ support cfg B ≠ ∅ ∧ ¬ Gathered cfg

/-- Two A positions and some B robot (AB*A, ABA, AB+A). -/
def TwoA (cfg : Config n) : Prop := (support cfg A).card = 2 ∧ support cfg B ≠ ∅

theorem support_subset_seenSet' (cfg : Config n) (c : Fin 2) : support cfg c ⊆ seenSet cfg := by
  intro x hx
  obtain ⟨j, -, hj⟩ := (mem_support_iff cfg c x).mp hx
  exact (mem_seenSet_iff cfg x).mpr ⟨j, hj⟩

theorem seenSet_eq_singleton_of_gathered {cfg : Config n} [NeZero n] (h : Gathered cfg) :
    ∃ g, seenSet cfg = {g} := by
  obtain ⟨g, hg⟩ := h
  refine ⟨g, ?_⟩
  ext x
  rw [mem_seenSet_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨j, rfl⟩
    exact hg j
  · rintro rfl
    exact ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩, hg _⟩

theorem card_seenSet_gathered {cfg : Config n} [NeZero n] (h : Gathered cfg) :
    (seenSet cfg).card = 1 := by
  obtain ⟨g, hg⟩ := seenSet_eq_singleton_of_gathered h
  rw [hg, Finset.card_singleton]

theorem not_gathered_of_two_le {cfg : Config n} [NeZero n] (c : Fin 2)
    (h : 2 ≤ (support cfg c).card) : ¬ Gathered cfg := by
  intro hg
  have := Finset.card_le_card (support_subset_seenSet' cfg c)
  rw [card_seenSet_gathered hg] at this
  omega

theorem ldsLength_gathered {cfg : Config n} [NeZero n] (h : Gathered cfg) : ldsLength cfg = 0 := by
  obtain ⟨g, hg⟩ := seenSet_eq_singleton_of_gathered h
  have hs := longestPair_spec (seenSet cfg) ⟨g, by rw [hg]; exact Finset.mem_singleton_self g⟩
  obtain ⟨h1, h2, -⟩ := hs
  rw [hg, Finset.mem_singleton] at h1 h2
  unfold ldsLength ends
  rw [hg, h1, h2, dist_self]

theorem A_ne_empty_of_card {cfg : Config n} {k : ℕ} (hk : 1 ≤ k) (h : k ≤ (support cfg A).card) :
    support cfg A ≠ ∅ := by
  intro he
  rw [he, Finset.card_empty] at h
  omega

/-! ## Rank evaluations -/

theorem rank_gathered {cfg : Config n} (h : Gathered cfg) : rank cfg = 0 := by
  simp [rank, h]

theorem rank_allA3 [NeZero n] {cfg : Config n} (h : AllA3 cfg) : rank cfg = 5 := by
  have h3 := h.2
  have hng := not_gathered_of_two_le A (by omega : 2 ≤ (support cfg A).card)
  have hA := A_ne_empty_of_card (by norm_num : 1 ≤ 3) h3
  have h2 : (support cfg A).card ≠ 2 := by omega
  simp [rank, hng, hA, h.1, h2]

theorem rank_AA [NeZero n] {cfg : Config n} (h : PhaseAA cfg) : rank cfg = 3 := by
  have hng := not_gathered_of_two_le A h.2.ge
  have hA := A_ne_empty_of_card (by norm_num : 1 ≤ 2) h.2.ge
  simp [rank, hng, hA, h.1, h.2]

theorem rank_allB {cfg : Config n} (h : AllB cfg) : rank cfg = 4 := by
  simp [rank, h.1, h.2]

theorem rank_oneA {cfg : Config n} (h : OneA cfg) : rank cfg = 1 := by
  have hA := A_ne_empty_of_card le_rfl h.1.ge
  simp [rank, h.2.2, hA, h.2.1, h.1]

theorem rank_twoA [NeZero n] {cfg : Config n} (h : TwoA cfg) : rank cfg = 2 := by
  have hng := not_gathered_of_two_le A h.1.ge
  have hA := A_ne_empty_of_card (by norm_num : 1 ≤ 2) h.1.ge
  simp [rank, hng, hA, h.2, h.1]

/-- Under the invariant the phases are exhaustive. -/
theorem phase_cases [NeZero n] {cfg : Config n} (hInv : Inv cfg) :
    Gathered cfg ∨ AllA3 cfg ∨ PhaseAA cfg ∨ AllB cfg ∨ OneA cfg ∨ TwoA cfg := by
  by_cases hg : Gathered cfg
  · exact Or.inl hg
  by_cases hA : support cfg A = ∅
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hA, hg⟩)))
  by_cases hB : support cfg B = ∅
  · -- all A
    have hcard : (support cfg A).card ≠ 1 := by
      intro h1
      obtain ⟨g, hgA⟩ := Finset.card_eq_one.mp h1
      apply hg
      refine ⟨g, fun i => ?_⟩
      have hi : (cfg i).1 ∈ support cfg A := by
        rcases colour_cases (cfg i).2 with hc | hc
        · exact (mem_support_iff cfg A _).mpr ⟨i, hc, rfl⟩
        · exfalso
          have : (cfg i).1 ∈ support cfg B := (mem_support_iff cfg B _).mpr ⟨i, hc, rfl⟩
          rw [hB] at this
          exact Finset.notMem_empty _ this
      rw [hgA] at hi
      exact Finset.mem_singleton.mp hi
    have hpos : 0 < (support cfg A).card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hA)
    by_cases h2 : (support cfg A).card = 2
    · exact Or.inr (Or.inr (Or.inl ⟨hB, h2⟩))
    · exact Or.inr (Or.inl ⟨hB, by omega⟩)
  · -- mixed: the invariant bounds the A support by the two ends
    have hsub : support cfg A ⊆ {(ends cfg).1, (ends cfg).2} := by
      rcases hInv.2 with h | h | h
      · exact absurd h hB
      · exact absurd h hA
      · exact h
    have hle : (support cfg A).card ≤ 2 :=
      (Finset.card_le_card hsub).trans (Finset.card_le_two)
    have hpos : 0 < (support cfg A).card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hA)
    by_cases h2 : (support cfg A).card = 2
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h2, hB⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, hB, hg⟩))))

/-! ## The measure of a gathered configuration -/

theorem countA_gathered {cfg : Config n} (h : Gathered cfg) : countA cfg = 0 := by
  simp [countA, h]

theorem pending_gathered {cfg : Config n} [NeZero n] (h : Gathered cfg) (i : Fin n) :
    pending cfg i = 0 := by
  obtain ⟨g, hg⟩ := h
  have hcard : (support cfg A).card ≤ 1 := by
    have := Finset.card_le_card (support_subset_seenSet' cfg A)
    rw [card_seenSet_gathered ⟨g, hg⟩] at this
    exact this
  unfold pending
  split_ifs with h1 h2 h3 h4
  all_goals try rfl
  all_goals try omega
  have hA : support cfg A ≠ ∅ := h3
  obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hA
  have h1' : (support cfg A).card = 1 := by
    have := Finset.card_pos.mpr ⟨x, hx⟩
    omega
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp h1'
  rw [hy, onlyPoint_singleton]
  have : y ∈ seenSet cfg := support_subset_seenSet' cfg A (by rw [hy]; exact Finset.mem_singleton_self y)
  obtain ⟨j, hj⟩ := (mem_seenSet_iff cfg y).mp this
  rw [← hj, hg j, hg i, dist_self]

theorem cnt_gathered {cfg : Config n} [NeZero n] (h : Gathered cfg) : cnt cfg = 0 := by
  unfold cnt
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _
  simp [pending_gathered h i]

theorem total_gathered {cfg : Config n} [NeZero n] (h : Gathered cfg) : total cfg = 0 := by
  unfold total
  simp [pending_gathered h]

theorem measure_gathered {cfg : Config n} [NeZero n] (h : Gathered cfg) (δ : ℝ) :
    measure δ cfg = toLex (0, toLex (0, toLex (0, toLex (0, 0)))) := by
  unfold measure
  rw [ldsLength_gathered h, rank_gathered h, countA_gathered h, cnt_gathered h, total_gathered h]
  simp

theorem bot_le_measure (δ : ℝ) (cfg : Config n) :
    toLex (0, toLex (0, toLex (0, toLex (0, 0)))) ≤ measure δ cfg := by
  unfold measure
  simp only [Prod.Lex.le_iff, ofLex_toLex]
  omega

/-! ## Comparison by components -/

theorem measure_le_of {δ : ℝ} {cfg cfg' : Config n}
    (h1 : ⌊ldsLength cfg' / δ⌋₊ ≤ ⌊ldsLength cfg / δ⌋₊)
    (h2 : ⌊ldsLength cfg' / δ⌋₊ = ⌊ldsLength cfg / δ⌋₊ →
      rank cfg' < rank cfg ∨ (rank cfg' = rank cfg ∧
        (countA cfg' < countA cfg ∨ (countA cfg' = countA cfg ∧
          (cnt cfg' < cnt cfg ∨ (cnt cfg' = cnt cfg ∧
            ⌊total cfg' / δ⌋₊ ≤ ⌊total cfg / δ⌋₊)))))) :
    measure δ cfg' ≤ measure δ cfg := by
  unfold measure
  rw [Prod.Lex.le_iff]
  rcases lt_or_eq_of_le h1 with h | h
  · exact Or.inl h
  · refine Or.inr ⟨h, ?_⟩
    rw [Prod.Lex.le_iff]
    rcases h2 h with h' | ⟨hr, h'⟩
    · exact Or.inl h'
    · refine Or.inr ⟨hr, ?_⟩
      rw [Prod.Lex.le_iff]
      rcases h' with h'' | ⟨hc, h''⟩
      · exact Or.inl h''
      · refine Or.inr ⟨hc, ?_⟩
        rw [Prod.Lex.le_iff]
        rcases h'' with h3 | ⟨hk, h3⟩
        · exact Or.inl h3
        · exact Or.inr ⟨hk, h3⟩

theorem measure_lt_of {δ : ℝ} {cfg cfg' : Config n}
    (h1 : ⌊ldsLength cfg' / δ⌋₊ ≤ ⌊ldsLength cfg / δ⌋₊)
    (h2 : ⌊ldsLength cfg' / δ⌋₊ = ⌊ldsLength cfg / δ⌋₊ →
      rank cfg' < rank cfg ∨ (rank cfg' = rank cfg ∧
        (countA cfg' < countA cfg ∨ (countA cfg' = countA cfg ∧
          (cnt cfg' < cnt cfg ∨ (cnt cfg' = cnt cfg ∧
            ⌊total cfg' / δ⌋₊ < ⌊total cfg / δ⌋₊)))))) :
    measure δ cfg' < measure δ cfg := by
  unfold measure
  rw [Prod.Lex.lt_iff]
  rcases lt_or_eq_of_le h1 with h | h
  · exact Or.inl h
  · refine Or.inr ⟨h, ?_⟩
    rw [Prod.Lex.lt_iff]
    rcases h2 h with h' | ⟨hr, h'⟩
    · exact Or.inl h'
    · refine Or.inr ⟨hr, ?_⟩
      rw [Prod.Lex.lt_iff]
      rcases h' with h'' | ⟨hc, h''⟩
      · exact Or.inl h''
      · refine Or.inr ⟨hc, ?_⟩
        rw [Prod.Lex.lt_iff]
        rcases h'' with h3 | ⟨hk, h3⟩
        · exact Or.inl h3
        · exact Or.inr ⟨hk, h3⟩

/-- Equal measures have equal components. -/
theorem measure_eq_iff {δ : ℝ} {cfg cfg' : Config n} :
    measure δ cfg' = measure δ cfg ↔
      ⌊ldsLength cfg' / δ⌋₊ = ⌊ldsLength cfg / δ⌋₊ ∧ rank cfg' = rank cfg ∧
        countA cfg' = countA cfg ∧ cnt cfg' = cnt cfg ∧
        ⌊total cfg' / δ⌋₊ = ⌊total cfg / δ⌋₊ := by
  unfold measure
  simp only [toLex_inj, Prod.mk.injEq]

end MobilityMatters.Variants.Gathering.TwoColourProgram
