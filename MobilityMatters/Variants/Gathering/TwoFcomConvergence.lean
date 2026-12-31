module

public import MobilityMatters.Variants.Gathering.TwoFcomRendezvous

@[expose] public section

/-!
# Theorem 16 of Flocchini et al. for the analytical round

Source: Flocchini2016Constant (arXiv:1306.1956v1), Algorithm 3 and Theorem 16
(PDF p. 12--13): two robots with an external light (FCOM) of three colours
`A`, `B`, `C`, under a fair SSYNC scheduler with non-rigid moves of minimum
distance `δ`, no agreement on units or axes and an arbitrary initial
colouring, rendezvous.  The definitions are in `TwoFcomRendezvous.lean`; this
file proves the convergence as a measure argument.

The measure `measure δ cfg = (⌊gap/δ⌋₊, rank cfg)`, ordered lexicographically,
never increases along a round (`measure_step_le`).  Outside the gathered
configurations some robot is a *witness* (`witness_exists`): its activation
makes the measure drop (`witness_progress`), and a round that leaves the measure
unchanged keeps it a witness (`witness_stable`).  The generic fairness lemma
`fair_measure_reaches_goal` then gives the rendezvous, and the gathered
configurations are fixed points of every round (`gathered_step`).

| Source item | Lean declaration | Status |
|---|---|---|
| the colour map of Algorithm 3 is a fixed-point-free bijection | `nextColour_ne`, `nextColour_injective` | PROVED |
| every destination lies between the two robots | `dest_mem_segment`, `step_mem_segment` | PROVED |
| the distance never increases (proof of Theorem 16) | `gap_step_le` | PROVED |
| a rendezvous is kept forever | `gathered_step`, `gathered_step'` | PROVED |
| the `-δ` step of the equal-colour cycle `(A, A) → (B, B)` | `gap_le_of_AA` | PROVED |
| the `-δ` step of the unequal-colour cycle, `B` facing `C` | `gap_le_of_BC` | PROVED |
| the measure never increases | `rank_step_le_or_floor_lt`, `measure_step_le` | PROVED |
| the witness robot | `witness_exists`, `witness_stable`, `witness_progress` | PROVED |
| Theorem 16 (analytical round, fair SSYNC, non-rigid) | `rendezvous_gathers` | PROVED |
-/

namespace MobilityMatters.Variants.Gathering.TwoFcomRendezvous

open Classical MobilityMatters MobilityMatters.Plane MobilityMatters.Schedule
  MobilityMatters.Variants.Gathering.TwoColourProgram

/-! ## Colours and robots -/

/-- The three colours of Algorithm 3. -/
theorem colour_cases (c : Fin 3) : c = cA ∨ c = cB ∨ c = cC := by
  fin_cases c <;> simp [cA, cB, cC]

/-- The two robots. -/
theorem fin_two_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

/-- Algorithm 3, line 2: facing `A`, the new colour is `B`. -/
@[simp] theorem nextColour_cA : nextColour cA = cB := by decide

/-- Algorithm 3, line 5: facing `B`, the new colour is `C`. -/
@[simp] theorem nextColour_cB : nextColour cB = cC := by decide

/-- Algorithm 3, line 7: facing `C`, the new colour is `A`. -/
@[simp] theorem nextColour_cC : nextColour cC = cA := by decide

/-- The colour map of Algorithm 3 has no fixed point. -/
theorem nextColour_ne (c : Fin 3) : nextColour c ≠ c := by
  fin_cases c <;> decide

/-- The colour map of Algorithm 3 is a bijection of the three colours. -/
theorem nextColour_injective : Function.Injective nextColour := by
  intro a b h
  fin_cases a <;> fin_cases b <;> revert h <;> decide

/-! ## Positions: destinations lie between the robots -/

/-- Algorithm 3, line 3: facing `A`, the destination is the midpoint. -/
theorem dest_cA (own oth : P) : dest own oth cA = Plane.midpoint own oth := by
  simp [dest]

/-- Algorithm 3, line 5: facing `B`, the robot stays. -/
theorem dest_cB (own oth : P) : dest own oth cB = own := by
  simp [dest, cA, cB]

/-- Algorithm 3, line 8: facing `C`, the destination is the other robot. -/
theorem dest_cC (own oth : P) : dest own oth cC = oth := by
  simp [dest, cA, cB, cC]

/-- A move toward the own position stays there (`stopPoint_self` of the singleton phase,
restated here to keep the imports to the definitions module). -/
theorem stopPoint_same (p : P) (τ δ : ℝ) : stopPoint p p τ δ = p := by
  unfold stopPoint
  split_ifs <;> simp

/-- Two robots at one point have that point as destination. -/
theorem dest_self (p : P) (c : Fin 3) : dest p p c = p := by
  unfold dest
  split_ifs
  · exact half_add_self p
  · rfl
  · rfl

/-- Every destination of Algorithm 3 lies on the segment of the two positions. -/
theorem dest_mem_segment (own oth : P) (c : Fin 3) : dest own oth c ∈ segment ℝ own oth := by
  unfold dest
  split_ifs
  · exact TwoColourProgram.midpoint_mem_segment own oth
  · exact left_mem_segment ℝ own oth
  · exact right_mem_segment ℝ own oth

/-- One SSYNC round, for an active robot. -/
theorem step_of_mem {δ : ℝ} {act : Set (Fin 2)} {τ : Fin 2 → ℝ} {cfg : Config} {i : Fin 2}
    (hi : i ∈ act) :
    step δ act τ cfg i =
      (stopPoint (cfg i).1 (dest (cfg i).1 (cfg (other i)).1 (cfg (other i)).2) (τ i) δ,
        nextColour (cfg (other i)).2) := by
  simp only [step, rule, hi, ↓reduceIte]

/-- One SSYNC round, for an idle robot. -/
theorem step_of_not_mem {δ : ℝ} {act : Set (Fin 2)} {τ : Fin 2 → ℝ} {cfg : Config} {i : Fin 2}
    (hi : i ∉ act) : step δ act τ cfg i = cfg i := by
  simp only [step, hi, ↓reduceIte]

/-- The colour after one round. -/
theorem step_colour (δ : ℝ) (act : Set (Fin 2)) (τ : Fin 2 → ℝ) (cfg : Config) (i : Fin 2) :
    (step δ act τ cfg i).2 = if i ∈ act then nextColour (cfg (other i)).2 else (cfg i).2 := by
  by_cases hi : i ∈ act
  · rw [step_of_mem hi, ite_eq_left hi]
  · rw [step_of_not_mem hi, ite_eq_right hi]

/-- Each robot lies on the segment of the two positions. -/
theorem pos_mem_segment (cfg : Config) (i : Fin 2) :
    (cfg i).1 ∈ segment ℝ (cfg 0).1 (cfg 1).1 := by
  rcases fin_two_cases i with rfl | rfl
  · exact left_mem_segment ℝ _ _
  · exact right_mem_segment ℝ _ _

/-- The segment from a robot to the other is the segment of the two positions. -/
theorem segment_other (cfg : Config) (i : Fin 2) :
    segment ℝ (cfg i).1 (cfg (other i)).1 = segment ℝ (cfg 0).1 (cfg 1).1 := by
  rcases fin_two_cases i with rfl | rfl
  · rfl
  · exact segment_symm ℝ _ _

/-- The distance between the robots, seen from robot `i`. -/
theorem gap_eq (cfg : Config) (i : Fin 2) : gap cfg = dist (cfg i).1 (cfg (other i)).1 := by
  rcases fin_two_cases i with rfl | rfl
  · rfl
  · exact dist_comm _ _

/-- Not gathered, seen from robot `i`. -/
theorem not_gathered_iff (cfg : Config) (i : Fin 2) :
    ¬ Gathered cfg ↔ (cfg i).1 ≠ (cfg (other i)).1 := by
  rcases fin_two_cases i with rfl | rfl
  · exact Iff.rfl
  · exact ne_comm

/-- Both new positions lie on the old segment. -/
theorem step_mem_segment (δ : ℝ) (act : Set (Fin 2)) (τ : Fin 2 → ℝ) (cfg : Config) (i : Fin 2) :
    (step δ act τ cfg i).1 ∈ segment ℝ (cfg 0).1 (cfg 1).1 := by
  by_cases hi : i ∈ act
  · rw [step_of_mem hi]
    apply stopPoint_mem_segment_of_mem (pos_mem_segment cfg i)
    rw [← segment_other cfg i]
    exact dest_mem_segment _ _ _
  · rw [step_of_not_mem hi]
    exact pos_mem_segment cfg i

/-- The distance between the robots never increases. -/
theorem gap_step_le (δ : ℝ) (act : Set (Fin 2)) (τ : Fin 2 → ℝ) (cfg : Config) :
    gap (step δ act τ cfg) ≤ gap cfg :=
  (segment_dist_le (step_mem_segment δ act τ cfg 0) (step_mem_segment δ act τ cfg 1)).1

/-- The distance is nonnegative. -/
theorem gap_nonneg (cfg : Config) : 0 ≤ gap cfg := dist_nonneg

/-- A rendezvous is a fixed point of every round: the positions do not change. -/
theorem gathered_step (δ : ℝ) (act : Set (Fin 2)) (τ : Fin 2 → ℝ) {cfg : Config} (h : Gathered cfg)
    (i : Fin 2) : (step δ act τ cfg i).1 = (cfg i).1 := by
  have hoth : (cfg (other i)).1 = (cfg i).1 := by
    rcases fin_two_cases i with rfl | rfl
    · exact h.symm
    · exact h
  by_cases hi : i ∈ act
  · rw [step_of_mem hi]
    dsimp only
    rw [hoth, dest_self, stopPoint_same]
  · rw [step_of_not_mem hi]

/-- A rendezvous is kept by every round. -/
theorem gathered_step' (δ : ℝ) (act : Set (Fin 2)) (τ : Fin 2 → ℝ) {cfg : Config}
    (h : Gathered cfg) : Gathered (step δ act τ cfg) := by
  unfold Gathered
  rw [gathered_step δ act τ h 0, gathered_step δ act τ h 1]
  exact h

/-! ## The rank -/

/-- The rank of a gathered configuration. -/
theorem rank_of_gathered {cfg : Config} (h : Gathered cfg) : rank cfg = 0 := ite_eq_left h

/-- The rank of a configuration that is not gathered. -/
theorem rank_of_not_gathered {cfg : Config} (h : ¬ Gathered cfg) :
    rank cfg = pairRank (cfg 0).2 (cfg 1).2 := ite_eq_right h

/-- Every pair of colours has rank at least `1`. -/
theorem pairRank_pos (x y : Fin 3) : 1 ≤ pairRank x y := by
  unfold pairRank; split_ifs <;> omega

/-- Unequal colours have rank at most `3`. -/
theorem pairRank_ne_le {x y : Fin 3} (h : x ≠ y) : pairRank x y ≤ 3 := by
  unfold pairRank; split_ifs <;> omega

/-- Equal colours have rank at least `4`. -/
theorem pairRank_eq_ge (x : Fin 3) : 4 ≤ pairRank x x := by
  unfold pairRank; split_ifs <;> omega

/-- A configuration that is not gathered has positive rank. -/
theorem rank_pos {cfg : Config} (h : ¬ Gathered cfg) : 1 ≤ rank cfg := by
  rw [rank_of_not_gathered h]; exact pairRank_pos _ _

/-! ## The measure: comparison lemmas -/

/-- The first component of the measure never increases. -/
theorem floor_step_le {δ : ℝ} (hδ : 0 < δ) (act : Set (Fin 2)) (τ : Fin 2 → ℝ) (cfg : Config) :
    ⌊gap (step δ act τ cfg) / δ⌋₊ ≤ ⌊gap cfg / δ⌋₊ :=
  floor_div_le_floor_div hδ (gap_nonneg _) (gap_step_le δ act τ cfg)

/-- Lexicographic comparison: first component not larger, rank not larger. -/
theorem measure_le_of_rank_le {δ : ℝ} {cfg cfg' : Config}
    (h1 : ⌊gap cfg' / δ⌋₊ ≤ ⌊gap cfg / δ⌋₊) (h2 : rank cfg' ≤ rank cfg) :
    measure δ cfg' ≤ measure δ cfg := by
  unfold measure
  rw [Prod.Lex.le_iff]
  rcases h1.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, h2⟩

/-- Lexicographic comparison: the first component drops. -/
theorem measure_lt_of_floor_lt {δ : ℝ} {cfg cfg' : Config}
    (h : ⌊gap cfg' / δ⌋₊ < ⌊gap cfg / δ⌋₊) : measure δ cfg' < measure δ cfg := by
  unfold measure
  rw [Prod.Lex.lt_iff]
  exact Or.inl h

/-- Lexicographic comparison: first component not larger, rank drops. -/
theorem measure_lt_of_rank_lt {δ : ℝ} {cfg cfg' : Config}
    (h1 : ⌊gap cfg' / δ⌋₊ ≤ ⌊gap cfg / δ⌋₊) (h2 : rank cfg' < rank cfg) :
    measure δ cfg' < measure δ cfg := by
  unfold measure
  rw [Prod.Lex.lt_iff]
  rcases h1.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, h2⟩

/-! ## The two `-δ` steps -/

/-- Proof of Theorem 16, the step `(A, A) → (B, B)` with both robots active: both move to
the midpoint, and if they do not meet there the distance lost at least `δ`. -/
theorem gap_le_of_AA {δ : ℝ} (hδ : 0 < δ) {act : Set (Fin 2)} {τ : Fin 2 → ℝ} {cfg : Config}
    (h0 : (0 : Fin 2) ∈ act) (h1 : (1 : Fin 2) ∈ act) (hA0 : (cfg 0).2 = cA)
    (hA1 : (cfg 1).2 = cA) (hng : ¬ Gathered (step δ act τ cfg)) :
    gap (step δ act τ cfg) ≤ gap cfg - δ := by
  have hp' : (step δ act τ cfg 0).1 =
      stopPoint (cfg 0).1 (Plane.midpoint (cfg 0).1 (cfg 1).1) (τ 0) δ := by
    rw [step_of_mem h0]
    dsimp only
    rw [other_zero, hA1, dest_cA]
  have hq' : (step δ act τ cfg 1).1 =
      stopPoint (cfg 1).1 (Plane.midpoint (cfg 0).1 (cfg 1).1) (τ 1) δ := by
    rw [step_of_mem h1]
    dsimp only
    rw [other_one, hA0, dest_cA, Plane.midpoint_comm]
  have hgap : gap cfg = dist (cfg 0).1 (cfg 1).1 := rfl
  have hgap' : gap (step δ act τ cfg) =
      dist (step δ act τ cfg 0).1 (step δ act τ cfg 1).1 := rfl
  have hng' : (step δ act τ cfg 0).1 ≠ (step δ act τ cfg 1).1 := hng
  rw [hp', hq'] at hng' hgap'
  rw [hgap', hgap]
  have hpm := TwoColourProgram.dist_midpoint_left (cfg 0).1 (cfg 1).1
  have hqm := TwoColourProgram.dist_midpoint_right (cfg 0).1 (cfg 1).1
  have htri := dist_triangle (stopPoint (cfg 0).1 (Plane.midpoint (cfg 0).1 (cfg 1).1) (τ 0) δ)
    (Plane.midpoint (cfg 0).1 (cfg 1).1)
    (stopPoint (cfg 1).1 (Plane.midpoint (cfg 0).1 (cfg 1).1) (τ 1) δ)
  rw [dist_comm (Plane.midpoint (cfg 0).1 (cfg 1).1)
    (stopPoint (cfg 1).1 (Plane.midpoint (cfg 0).1 (cfg 1).1) (τ 1) δ)] at htri
  have hp2 := dist_stopPoint_le (x := (cfg 0).1) (D := Plane.midpoint (cfg 0).1 (cfg 1).1)
    (τ := τ 0) hδ
  have hq2 := dist_stopPoint_le (x := (cfg 1).1) (D := Plane.midpoint (cfg 0).1 (cfg 1).1)
    (τ := τ 1) hδ
  by_cases hpm' : stopPoint (cfg 0).1 (Plane.midpoint (cfg 0).1 (cfg 1).1) (τ 0) δ =
      Plane.midpoint (cfg 0).1 (cfg 1).1
  · have hqm' : stopPoint (cfg 1).1 (Plane.midpoint (cfg 0).1 (cfg 1).1) (τ 1) δ ≠
        Plane.midpoint (cfg 0).1 (cfg 1).1 := fun h => hng' (hpm'.trans h.symm)
    have := (stopPoint_progress hδ hqm').2
    linarith
  · have := (stopPoint_progress hδ hpm').2
    linarith

/-- Proof of Theorem 16, the step out of `{B, C}` with the `B` robot active: it moves to the
`C` robot, which stays, and if it does not arrive the distance lost at least `δ`. -/
theorem gap_le_of_BC {δ : ℝ} (hδ : 0 < δ) {act : Set (Fin 2)} {τ : Fin 2 → ℝ} {cfg : Config}
    {i : Fin 2} (hi : i ∈ act) (hB : (cfg i).2 = cB) (hC : (cfg (other i)).2 = cC)
    (hng : ¬ Gathered (step δ act τ cfg)) : gap (step δ act τ cfg) ≤ gap cfg - δ := by
  have hp' : (step δ act τ cfg i).1 = stopPoint (cfg i).1 (cfg (other i)).1 (τ i) δ := by
    rw [step_of_mem hi]
    dsimp only
    rw [hC, dest_cC]
  have hq' : (step δ act τ cfg (other i)).1 = (cfg (other i)).1 := by
    by_cases hj : other i ∈ act
    · rw [step_of_mem hj]
      dsimp only
      rw [other_other, hB, dest_cB, stopPoint_same]
    · rw [step_of_not_mem hj]
  rw [not_gathered_iff _ i, hp', hq'] at hng
  rw [gap_eq _ i, gap_eq cfg i, hp', hq']
  exact (stopPoint_progress hδ hng).2

/-! ## The rank along a round -/

/-- Proof of Theorem 16, the case analysis: when neither the old nor the new configuration is
gathered, the rank does not increase unless the first component of the measure drops. -/
theorem rank_step_le_or_floor_lt {δ : ℝ} (hδ : 0 < δ) {act : Set (Fin 2)} {τ : Fin 2 → ℝ}
    {cfg : Config} (hng : ¬ Gathered cfg) (hng' : ¬ Gathered (step δ act τ cfg)) :
    rank (step δ act τ cfg) ≤ rank cfg ∨
      ⌊gap (step δ act τ cfg) / δ⌋₊ < ⌊gap cfg / δ⌋₊ := by
  rw [rank_of_not_gathered hng, rank_of_not_gathered hng', step_colour, step_colour,
    other_zero, other_one]
  rcases colour_cases (cfg 0).2 with hc0 | hc0 | hc0 <;>
  rcases colour_cases (cfg 1).2 with hc1 | hc1 | hc1 <;>
  by_cases h0 : (0 : Fin 2) ∈ act <;> by_cases h1 : (1 : Fin 2) ∈ act <;>
  simp only [hc0, hc1, h0, h1, ↓reduceIte, nextColour_cA, nextColour_cB, nextColour_cC] <;>
  first
    | exact Or.inl (by decide)
    | exact Or.inr (floor_div_lt_floor_div hδ
        (by linarith [gap_nonneg (step δ act τ cfg), gap_le_of_AA hδ h0 h1 hc0 hc1 hng'])
        (gap_le_of_AA hδ h0 h1 hc0 hc1 hng'))
    | exact Or.inr (floor_div_lt_floor_div hδ
        (by linarith [gap_nonneg (step δ act τ cfg), gap_le_of_BC hδ h0 hc0 hc1 hng'])
        (gap_le_of_BC hδ h0 hc0 hc1 hng'))
    | exact Or.inr (floor_div_lt_floor_div hδ
        (by linarith [gap_nonneg (step δ act τ cfg), gap_le_of_BC hδ h1 hc1 hc0 hng'])
        (gap_le_of_BC hδ h1 hc1 hc0 hng'))

/-- The measure never increases along a round. -/
theorem measure_step_le {δ : ℝ} (hδ : 0 < δ) (act : Set (Fin 2)) (τ : Fin 2 → ℝ) (cfg : Config) :
    measure δ (step δ act τ cfg) ≤ measure δ cfg := by
  have hfl := floor_step_le hδ act τ cfg
  by_cases hng' : Gathered (step δ act τ cfg)
  · exact measure_le_of_rank_le hfl (by rw [rank_of_gathered hng']; exact Nat.zero_le _)
  · have hng : ¬ Gathered cfg := fun h => hng' (gathered_step' δ act τ h)
    rcases rank_step_le_or_floor_lt hδ hng hng' with h | h
    · exact measure_le_of_rank_le hfl h
    · exact (measure_lt_of_floor_lt h).le

/-! ## The witness -/

/-- Outside the rendezvous some robot is a witness. -/
theorem witness_exists {cfg : Config} (hng : ¬ Gathered cfg) : ∃ i, Witness cfg i := by
  rcases colour_cases (cfg 0).2 with hc0 | hc0 | hc0 <;>
  rcases colour_cases (cfg 1).2 with hc1 | hc1 | hc1 <;>
  first
    | exact ⟨0, hng, by rw [other_zero, hc0, hc1]; decide⟩
    | exact ⟨1, hng, by rw [other_one, hc0, hc1]; decide⟩

/-- Proof of Theorem 16, the case analysis for an active witness: when the new configuration
is not gathered, the rank drops unless the first component of the measure drops. -/
theorem rank_step_lt_or_floor_lt {δ : ℝ} (hδ : 0 < δ) {act : Set (Fin 2)} {τ : Fin 2 → ℝ}
    {cfg : Config} {i : Fin 2} (hw : Witness cfg i) (hi : i ∈ act)
    (hng' : ¬ Gathered (step δ act τ cfg)) :
    rank (step δ act τ cfg) < rank cfg ∨
      ⌊gap (step δ act τ cfg) / δ⌋₊ < ⌊gap cfg / δ⌋₊ := by
  obtain ⟨hng, hw⟩ := hw
  rw [rank_of_not_gathered hng, rank_of_not_gathered hng', step_colour, step_colour,
    other_zero, other_one]
  rcases fin_two_cases i with rfl | rfl <;>
  simp only [other_zero, other_one] at hw <;>
  rcases colour_cases (cfg 0).2 with hc0 | hc0 | hc0 <;>
  rcases colour_cases (cfg 1).2 with hc1 | hc1 | hc1 <;>
  by_cases h0 : (0 : Fin 2) ∈ act <;> by_cases h1 : (1 : Fin 2) ∈ act <;>
  simp only [hc0, hc1, h0, h1, ↓reduceIte, nextColour_cA, nextColour_cB, nextColour_cC] at hw ⊢ <;>
  first
    | exact absurd hi h0
    | exact absurd hi h1
    | exact absurd hw (by decide)
    | exact Or.inl (by decide)
    | exact Or.inr (floor_div_lt_floor_div hδ
        (by linarith [gap_nonneg (step δ act τ cfg), gap_le_of_AA hδ h0 h1 hc0 hc1 hng'])
        (gap_le_of_AA hδ h0 h1 hc0 hc1 hng'))
    | exact Or.inr (floor_div_lt_floor_div hδ
        (by linarith [gap_nonneg (step δ act τ cfg), gap_le_of_BC hδ h0 hc0 hc1 hng'])
        (gap_le_of_BC hδ h0 hc0 hc1 hng'))
    | exact Or.inr (floor_div_lt_floor_div hδ
        (by linarith [gap_nonneg (step δ act τ cfg), gap_le_of_BC hδ h1 hc1 hc0 hng'])
        (gap_le_of_BC hδ h1 hc1 hc0 hng'))

/-- The activation of a witness lowers the measure. -/
theorem witness_progress {δ : ℝ} (hδ : 0 < δ) {act : Set (Fin 2)} {τ : Fin 2 → ℝ} {cfg : Config}
    {i : Fin 2} (hw : Witness cfg i) (hi : i ∈ act) :
    measure δ (step δ act τ cfg) < measure δ cfg := by
  have hfl := floor_step_le hδ act τ cfg
  by_cases hng' : Gathered (step δ act τ cfg)
  · exact measure_lt_of_rank_lt hfl (by rw [rank_of_gathered hng']; exact rank_pos hw.1)
  · rcases rank_step_lt_or_floor_lt hδ hw hi hng' with h | h
    · exact measure_lt_of_rank_lt hfl h
    · exact measure_lt_of_floor_lt h

/-- Equal colours, exactly the other robot active: the new colours differ. -/
theorem step_colours_ne_of_other_active {δ : ℝ} {act : Set (Fin 2)} {τ : Fin 2 → ℝ}
    {cfg : Config} {i : Fin 2} (hi : i ∉ act) (hj : other i ∈ act)
    (h : (cfg i).2 = (cfg (other i)).2) :
    (step δ act τ cfg 0).2 ≠ (step δ act τ cfg 1).2 := by
  have h0 : (step δ act τ cfg i).2 = (cfg i).2 := by rw [step_of_not_mem hi]
  have h1 : (step δ act τ cfg (other i)).2 = nextColour (cfg i).2 := by
    rw [step_of_mem hj]
    dsimp only
    rw [other_other]
  rcases fin_two_cases i with rfl | rfl
  · rw [other_zero] at h1
    rw [h0, h1]
    exact (nextColour_ne _).symm
  · rw [other_one] at h1
    rw [h0, h1]
    exact nextColour_ne _

/-- A round that leaves the measure unchanged keeps a witness a witness. -/
theorem witness_stable {δ : ℝ} (hδ : 0 < δ) {act : Set (Fin 2)} {τ : Fin 2 → ℝ} {cfg : Config}
    {i : Fin 2} (hw : Witness cfg i) (heq : measure δ (step δ act τ cfg) = measure δ cfg) :
    Witness (step δ act τ cfg) i := by
  have hfl := floor_step_le hδ act τ cfg
  have hng := hw.1
  by_cases hi : i ∈ act
  · exact absurd heq (witness_progress hδ hw hi).ne
  have hng' : ¬ Gathered (step δ act τ cfg) := by
    intro hg
    have := measure_lt_of_rank_lt hfl (by rw [rank_of_gathered hg]; exact rank_pos hng)
    exact this.ne heq
  refine ⟨hng', ?_⟩
  rw [step_colour, step_colour, ite_eq_right hi]
  by_cases hj : other i ∈ act
  · rw [ite_eq_left hj, other_other]
    rcases hw.2 with h | h | h | h
    · exfalso
      have hne := step_colours_ne_of_other_active (δ := δ) (τ := τ) hi hj h
      have h01 : (cfg 0).2 = (cfg 1).2 := by
        rcases fin_two_cases i with rfl | rfl
        · rw [other_zero] at h; exact h
        · rw [other_one] at h; exact h.symm
      have hlt : rank (step δ act τ cfg) < rank cfg := by
        rw [rank_of_not_gathered hng, rank_of_not_gathered hng', h01]
        have := pairRank_ne_le hne
        have := pairRank_eq_ge (cfg 1).2
        omega
      exact (measure_lt_of_rank_lt hfl hlt).ne heq
    · right; left
      exact ⟨h.1, by rw [h.1, nextColour_cB]⟩
    · right; right; left
      exact ⟨h.1, by rw [h.1, nextColour_cC]⟩
    · right; right; right
      exact ⟨h.1, by rw [h.1, nextColour_cA]⟩
  · rw [ite_eq_right hj]
    exact hw.2

/-! ## Theorem 16 -/

/-- **Theorem 16** for the analytical round: every fair execution of Algorithm 3 with non-rigid
moves of minimum `δ`, from every start and every initial colouring, gathers the two robots at one
point and keeps them there. -/
theorem rendezvous_gathers {σ : RoundSchedule (Fin 2)} (hfair : σ.Fair) {δ : ℝ} (hδ : 0 < δ)
    (cfg : ℕ → Config) (τ : ℕ → Fin 2 → ℝ)
    (hstep : ∀ t, cfg (t + 1) = step δ (σ t) (τ t) (cfg t)) :
    ∃ T g, ∀ t ≥ T, ∀ i, (cfg t i).1 = g := by
  obtain ⟨T, hT⟩ := fair_measure_reaches_goal (n := 2) σ hfair
    (fun t c c' => c' = step δ (σ t) (τ t) c) cfg hstep (fun _ => True) Gathered (measure δ)
    Witness
    (fun _ _ _ _ _ => trivial)
    (fun t c c' hg hs => by rw [hs]; exact gathered_step' δ (σ t) (τ t) hg)
    (fun t c c' _ hs => by rw [hs]; exact measure_step_le hδ (σ t) (τ t) c)
    (fun c _ hng => witness_exists hng)
    (fun t c c' i _ hw hs heq => by rw [hs] at heq ⊢; exact witness_stable hδ hw heq)
    (fun t c c' i _ hw hi hs => by rw [hs]; exact witness_progress hδ hw hi)
    trivial
  refine ⟨T, (cfg T 0).1, fun t ht i => ?_⟩
  have hfix : ∀ d, ∀ i, (cfg (T + d) i).1 = (cfg T i).1 := by
    intro d
    induction d with
    | zero => intro i; rfl
    | succ d ih =>
      intro i
      rw [← Nat.add_assoc, hstep (T + d), gathered_step _ _ _ (hT (T + d) (by omega)) i]
      exact ih i
  obtain ⟨d, rfl⟩ : ∃ d, t = T + d := ⟨t - T, by omega⟩
  rw [hfix d i]
  rcases fin_two_cases i with rfl | rfl
  · rfl
  · exact (hT T le_rfl).symm

end MobilityMatters.Variants.Gathering.TwoFcomRendezvous
