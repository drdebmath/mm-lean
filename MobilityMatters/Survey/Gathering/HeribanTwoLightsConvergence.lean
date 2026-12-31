module

public import MobilityMatters.Survey.Gathering.HeribanTwoLights

@[expose] public section

/-! Convergence of Heriban's rule for the plane's fair atomic rounds. -/
namespace MobilityMatters.Survey.Gathering.HeribanTwoLights

open Classical MobilityMatters MobilityMatters.Common
open MobilityMatters.Plane hiding other
open MobilityMatters.Schedule
open MobilityMatters.Variants.Gathering.TwoColourProgram
open MobilityMatters.Variants.Gathering.TwoFcomRendezvous (other other_zero other_one other_other other_ne eq_or_eq_other)

def Gathered (c : Config) : Prop := (c 0).1 = (c 1).1
noncomputable def gap (c : Config) : ℝ := dist (c 0).1 (c 1).1

theorem fin_two (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp

theorem pos_seg (c : Config) (i : Fin 2) : (c i).1 ∈ segment ℝ (c 0).1 (c 1).1 := by
  rcases fin_two i with rfl | rfl
  · exact left_mem_segment ℝ _ _
  · exact right_mem_segment ℝ _ _

theorem seg_other (c : Config) (i : Fin 2) :
    segment ℝ (c i).1 (c (other i)).1 = segment ℝ (c 0).1 (c 1).1 := by
  rcases fin_two i with rfl | rfl
  · rfl
  · exact segment_symm ℝ _ _

theorem gap_other (c : Config) (i : Fin 2) : gap c = dist (c i).1 (c (other i)).1 := by
  rcases fin_two i with rfl | rfl
  · rfl
  · exact dist_comm _ _

theorem ng_other (c : Config) (i : Fin 2) : ¬ Gathered c ↔ (c i).1 ≠ (c (other i)).1 := by
  rcases fin_two i with rfl | rfl
  · rfl
  · exact ne_comm

theorem stop_self (p : P) (τ δ : ℝ) : stopPoint p p τ δ = p := by
  unfold stopPoint
  split_ifs <;> simp

theorem rule_dest_seg (p q : P) (a b : Fin 2) : (rule p q a b).2 ∈ segment ℝ p q := by
  unfold rule
  split_ifs
  all_goals first | exact left_mem_segment ℝ p q | exact right_mem_segment ℝ p q | exact midpoint_mem_segment p q

theorem step_mem_seg (δ : ℝ) (act : Set (Fin 2)) (τ : Fin 2 → ℝ) (c : Config) (i : Fin 2) :
    (step δ act τ c i).1 ∈ segment ℝ (c 0).1 (c 1).1 := by
  by_cases hi : i ∈ act
  · simp only [step, hi, ↓reduceIte]
    apply stopPoint_mem_segment_of_mem (pos_seg c i)
    rw [← seg_other c i]
    exact rule_dest_seg _ _ _ _
  · simp only [step, hi, ↓reduceIte]
    exact pos_seg c i

theorem gap_step_le (δ : ℝ) (act : Set (Fin 2)) (τ : Fin 2 → ℝ) (c : Config) :
    gap (step δ act τ c) ≤ gap c :=
  (segment_dist_le (step_mem_seg δ act τ c 0) (step_mem_seg δ act τ c 1)).1

theorem gathered_step_pos (δ : ℝ) (act : Set (Fin 2)) (τ : Fin 2 → ℝ) {c : Config}
    (h : Gathered c) (i : Fin 2) : (step δ act τ c i).1 = (c i).1 := by
  have hq : (c (other i)).1 = (c i).1 := by
    rcases fin_two i with rfl | rfl
    · exact h.symm
    · exact h
  by_cases hi : i ∈ act
  · simp only [step, hi, ↓reduceIte]
    rw [hq]
    simp only [rule]
    split_ifs <;> simp only [stop_self]
  · simp only [step, hi, ↓reduceIte]

theorem gathered_step (δ : ℝ) (act : Set (Fin 2)) (τ : Fin 2 → ℝ) {c : Config}
    (h : Gathered c) : Gathered (step δ act τ c) := by
  unfold Gathered
  rw [gathered_step_pos δ act τ h 0, gathered_step_pos δ act τ h 1]
  exact h

/-- Two white robots activated together either meet or shrink their separation by δ. -/
theorem gap_white_white {δ : ℝ} (hδ : 0 < δ) {act : Set (Fin 2)} {τ : Fin 2 → ℝ} {c : Config}
    (h0 : (0 : Fin 2) ∈ act) (h1 : (1 : Fin 2) ∈ act)
    (hc0 : (c 0).2 = white) (hc1 : (c 1).2 = white)
    (hn : ¬ Gathered c) (hn' : ¬ Gathered (step δ act τ c)) :
    gap (step δ act τ c) ≤ gap c - δ := by
  have hne0 : (c 0).1 ≠ (c 1).1 := hn
  have hp : (step δ act τ c 0).1 = stopPoint (c 0).1 (Plane.midpoint (c 0).1 (c 1).1) (τ 0) δ := by
    simp [step, h0, rule, hc0, hc1, hne0]
  have hq : (step δ act τ c 1).1 = stopPoint (c 1).1 (Plane.midpoint (c 0).1 (c 1).1) (τ 1) δ := by
    have hne : (c 1).1 ≠ (c 0).1 := Ne.symm hn
    simp [step, h1, rule, hc0, hc1, hne, Plane.midpoint_comm]
  have hne : (step δ act τ c 0).1 ≠ (step δ act τ c 1).1 := hn'
  rw [hp, hq] at hne
  have htri := dist_triangle (stopPoint (c 0).1 (Plane.midpoint (c 0).1 (c 1).1) (τ 0) δ)
    (Plane.midpoint (c 0).1 (c 1).1)
    (stopPoint (c 1).1 (Plane.midpoint (c 0).1 (c 1).1) (τ 1) δ)
  have hm0 := MobilityMatters.Variants.Gathering.TwoColourProgram.dist_midpoint_left (c 0).1 (c 1).1
  have hm1 := MobilityMatters.Variants.Gathering.TwoColourProgram.dist_midpoint_right (c 0).1 (c 1).1
  have hl := dist_stopPoint_le (x := (c 0).1) (D := Plane.midpoint (c 0).1 (c 1).1) (τ := τ 0) hδ
  have hr := dist_stopPoint_le (x := (c 1).1) (D := Plane.midpoint (c 0).1 (c 1).1) (τ := τ 1) hδ
  rw [dist_comm (Plane.midpoint _ _) _] at htri
  change dist (step δ act τ c 0).1 (step δ act τ c 1).1 ≤ dist (c 0).1 (c 1).1 - δ
  rw [hp, hq]
  by_cases hreach : stopPoint (c 0).1 (Plane.midpoint (c 0).1 (c 1).1) (τ 0) δ = Plane.midpoint (c 0).1 (c 1).1
  · have hnreach : stopPoint (c 1).1 (Plane.midpoint (c 0).1 (c 1).1) (τ 1) δ ≠ Plane.midpoint (c 0).1 (c 1).1 := fun h => hne (hreach.trans h.symm)
    have hh := (stopPoint_progress hδ hnreach).2
    linarith
  · have hh := (stopPoint_progress hδ hreach).2
    linarith

/-- In a mixed configuration the white robot moves toward the stationary black robot. -/
theorem gap_mixed {δ : ℝ} (hδ : 0 < δ) {act : Set (Fin 2)} {τ : Fin 2 → ℝ} {c : Config}
    {i : Fin 2} (hi : i ∈ act) (hw : (c i).2 = white) (hb : (c (other i)).2 = black)
    (hn : ¬ Gathered c) (hn' : ¬ Gathered (step δ act τ c)) :
    gap (step δ act τ c) ≤ gap c - δ := by
  have hn_i := (ng_other c i).mp hn
  have hp : (step δ act τ c i).1 = stopPoint (c i).1 (c (other i)).1 (τ i) δ := by
    simp [step, hi, rule, hw, hb, hn_i, white, black]
  have hq : (step δ act τ c (other i)).1 = (c (other i)).1 := by
    by_cases hj : other i ∈ act
    · simp [step, hj, rule, hw, hb, other_other, white, black, stop_self]
    · simp [step, hj]
  have hn' := (ng_other _ i).mp hn'
  rw [hp, hq] at hn'
  rw [gap_other _ i, gap_other c i, hp, hq]
  exact (stopPoint_progress hδ hn').2

/-- Rank of a non-gathered colour pair: mixed < white-white < black-black. -/
def pairRank (a b : Fin 2) : ℕ :=
  if a ≠ b then 1 else if a = white then 2 else 3

noncomputable def rank (c : Config) : ℕ :=
  if Gathered c then 0 else pairRank (c 0).2 (c 1).2

noncomputable def measure (δ : ℝ) (c : Config) : ℕ ×ₗ ℕ :=
  toLex (⌊gap c / δ⌋₊, rank c)

def Witness (c : Config) (i : Fin 2) : Prop :=
  ¬ Gathered c ∧ ((c i).2 = (c (other i)).2 ∨ (c i).2 = white)

theorem rank_pos {c : Config} (h : ¬ Gathered c) : 0 < rank c := by
  simp only [rank, if_neg h, pairRank]
  split_ifs <;> omega

theorem measure_le_rank {δ : ℝ} {c d : Config}
    (h1 : ⌊gap d / δ⌋₊ ≤ ⌊gap c / δ⌋₊) (h2 : rank d ≤ rank c) : measure δ d ≤ measure δ c := by
  unfold measure
  rw [Prod.Lex.le_iff]
  rcases h1.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, h2⟩

theorem measure_lt_rank {δ : ℝ} {c d : Config}
    (h1 : ⌊gap d / δ⌋₊ ≤ ⌊gap c / δ⌋₊) (h2 : rank d < rank c) : measure δ d < measure δ c := by
  unfold measure
  rw [Prod.Lex.lt_iff]
  rcases h1.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, h2⟩

theorem measure_lt_gap {δ : ℝ} {c d : Config}
    (h : ⌊gap d / δ⌋₊ < ⌊gap c / δ⌋₊) : measure δ d < measure δ c := by
  unfold measure
  rw [Prod.Lex.lt_iff]
  exact Or.inl h

theorem floor_step_le {δ : ℝ} (hδ : 0 < δ) (act : Set (Fin 2)) (τ : Fin 2 → ℝ) (c : Config) :
    ⌊gap (step δ act τ c) / δ⌋₊ ≤ ⌊gap c / δ⌋₊ :=
  floor_div_le_floor_div hδ dist_nonneg (gap_step_le δ act τ c)

def next (a b : Fin 2) : Fin 2 :=
  if a = white then (if b = white then black else white)
  else (if b = black then white else black)

theorem step_colour {δ : ℝ} {act : Set (Fin 2)} {τ : Fin 2 → ℝ} {c : Config}
    (hn : ¬ Gathered c) (i : Fin 2) :
    (step δ act τ c i).2 = if i ∈ act then next (c i).2 (c (other i)).2 else (c i).2 := by
  have hne := (ng_other c i).mp hn
  by_cases hi : i ∈ act
  · simp [step, hi, rule, hne, next]
    generalize (c i).2 = a
    generalize (c (other i)).2 = b
    fin_cases a <;> fin_cases b <;> simp [white, black]
  · simp [step, hi]

theorem witness_exists {c : Config} (hn : ¬ Gathered c) : ∃ i, Witness c i := by
  by_cases h : (c 0).2 = (c 1).2
  · exact ⟨0, hn, Or.inl h⟩
  · have : (c 0).2 = white ∨ (c 1).2 = white := by
      generalize (c 0).2 = a at *
      generalize (c 1).2 = b at *
      fin_cases a <;> fin_cases b <;> simp_all [white]
    rcases this with h0 | h1
    · exact ⟨0, hn, Or.inr h0⟩
    · exact ⟨1, hn, Or.inr h1⟩

theorem colour_cases (x : Fin 2) : x = white ∨ x = black := by
  fin_cases x <;> simp [white, black]

theorem rank_step_le_or_floor_lt {δ : ℝ} (hδ : 0 < δ) {act : Set (Fin 2)} {τ : Fin 2 → ℝ}
    {c : Config} (hn : ¬ Gathered c) (hn' : ¬ Gathered (step δ act τ c)) :
    rank (step δ act τ c) ≤ rank c ∨
      ⌊gap (step δ act τ c) / δ⌋₊ < ⌊gap c / δ⌋₊ := by
  simp only [rank, if_neg hn, if_neg hn', step_colour hn, other_zero, other_one]
  rcases colour_cases (c 0).2 with hc0 | hc0 <;>
  rcases colour_cases (c 1).2 with hc1 | hc1 <;>
  by_cases h0 : (0 : Fin 2) ∈ act <;> by_cases h1 : (1 : Fin 2) ∈ act <;>
  simp only [hc0, hc1, h0, h1, ↓reduceIte, next, pairRank, white, black] <;>
  first
    | exact Or.inl (by decide)
    | exact Or.inr (floor_div_lt_floor_div hδ
        (by linarith [show 0 ≤ gap (step δ act τ c) from dist_nonneg,
          gap_white_white hδ h0 h1 hc0 hc1 hn hn'])
        (gap_white_white hδ h0 h1 hc0 hc1 hn hn'))

theorem measure_step_le {δ : ℝ} (hδ : 0 < δ) (act : Set (Fin 2)) (τ : Fin 2 → ℝ) (c : Config) :
    measure δ (step δ act τ c) ≤ measure δ c := by
  have hf := floor_step_le hδ act τ c
  by_cases hg : Gathered (step δ act τ c)
  · exact measure_le_rank hf (by simp only [rank, if_pos hg]; omega)
  · have hn : ¬ Gathered c := fun h => hg (gathered_step δ act τ h)
    rcases rank_step_le_or_floor_lt hδ hn hg with h | h
    · exact measure_le_rank hf h
    · exact (measure_lt_gap h).le

theorem rank_step_lt_or_floor_lt {δ : ℝ} (hδ : 0 < δ) {act : Set (Fin 2)} {τ : Fin 2 → ℝ}
    {c : Config} {i : Fin 2} (hw : Witness c i) (hi : i ∈ act)
    (hn' : ¬ Gathered (step δ act τ c)) :
    rank (step δ act τ c) < rank c ∨
      ⌊gap (step δ act τ c) / δ⌋₊ < ⌊gap c / δ⌋₊ := by
  have hn := hw.1
  simp only [rank, if_neg hn, if_neg hn', step_colour hn, other_zero, other_one]
  rcases fin_two i with rfl | rfl <;>
  simp only [Witness, other_zero, other_one] at hw <;>
  rcases colour_cases (c 0).2 with hc0 | hc0 <;>
  rcases colour_cases (c 1).2 with hc1 | hc1 <;>
  by_cases h0 : (0 : Fin 2) ∈ act <;> by_cases h1 : (1 : Fin 2) ∈ act <;>
  simp only [hc0, hc1, h0, h1, ↓reduceIte, next, pairRank, white, black] at hw ⊢ <;>
  first
    | exact absurd hi h0
    | exact absurd hi h1
    | exact absurd hw.2 (by decide)
    | exact Or.inl (by decide)
    | exact Or.inr (floor_div_lt_floor_div hδ
        (by linarith [show 0 ≤ gap (step δ act τ c) from dist_nonneg,
          gap_white_white hδ h0 h1 hc0 hc1 hn hn'])
        (gap_white_white hδ h0 h1 hc0 hc1 hn hn'))
    | exact Or.inr (floor_div_lt_floor_div hδ
        (by linarith [show 0 ≤ gap (step δ act τ c) from dist_nonneg,
          gap_mixed hδ h0 hc0 hc1 hn hn'])
        (gap_mixed hδ h0 hc0 hc1 hn hn'))
    | exact Or.inr (floor_div_lt_floor_div hδ
        (by linarith [show 0 ≤ gap (step δ act τ c) from dist_nonneg,
          gap_mixed hδ h1 hc1 hc0 hn hn'])
        (gap_mixed hδ h1 hc1 hc0 hn hn'))

theorem witness_progress {δ : ℝ} (hδ : 0 < δ) {act : Set (Fin 2)} {τ : Fin 2 → ℝ}
    {c : Config} {i : Fin 2} (hw : Witness c i) (hi : i ∈ act) :
    measure δ (step δ act τ c) < measure δ c := by
  have hf := floor_step_le hδ act τ c
  by_cases hg : Gathered (step δ act τ c)
  · exact measure_lt_rank hf (by simp only [rank, if_pos hg]; exact rank_pos hw.1)
  · rcases rank_step_lt_or_floor_lt hδ hw hi hg with h | h
    · exact measure_lt_rank hf h
    · exact measure_lt_gap h

theorem witness_stable {δ : ℝ} (hδ : 0 < δ) {act : Set (Fin 2)} {τ : Fin 2 → ℝ}
    {c : Config} {i : Fin 2} (hw : Witness c i)
    (heq : measure δ (step δ act τ c) = measure δ c) : Witness (step δ act τ c) i := by
  have hf := floor_step_le hδ act τ c
  have hn := hw.1
  have hi : i ∉ act := fun h => (witness_progress hδ hw h).ne heq
  have hn' : ¬ Gathered (step δ act τ c) := by
    intro hg
    have hlt := measure_lt_rank hf (by simp only [rank, if_pos hg]; exact rank_pos hn)
    exact hlt.ne heq
  refine ⟨hn', ?_⟩
  simp only [step_colour hn]
  rcases fin_two i with rfl | rfl <;>
  simp only [Witness, other_zero, other_one] at hw ⊢ <;>
  rcases colour_cases (c 0).2 with hc0 | hc0 <;>
  rcases colour_cases (c 1).2 with hc1 | hc1 <;>
  by_cases h0 : (0 : Fin 2) ∈ act <;> by_cases h1 : (1 : Fin 2) ∈ act <;>
  simp only [hc0, hc1, h0, h1, ↓reduceIte, next, white, black] at hw ⊢ <;>
  first
    | exact absurd hi h0
    | exact absurd hi h1
    | exact absurd hw.2 (by decide)
    | decide
    | exfalso
      apply (measure_lt_rank hf ?_).ne heq
      simp only [rank, if_neg hn, if_neg hn', step_colour hn, other_zero, other_one,
        hc0, hc1, h0, h1, ↓reduceIte, next, pairRank, white, black]
      decide

/-- Every fair round execution gathers from every starting position and colour.
This is the round-based semantics of the assembled ASYNC variant. -/
theorem rendezvous_gathers {σ : RoundSchedule (Fin 2)} (hfair : σ.Fair) {δ : ℝ} (hδ : 0 < δ)
    (cfg : ℕ → Config) (τ : ℕ → Fin 2 → ℝ)
    (hstep : ∀ t, cfg (t + 1) = step δ (σ t) (τ t) (cfg t)) :
    ∃ T g, ∀ t ≥ T, ∀ i, (cfg t i).1 = g := by
  obtain ⟨T, hT⟩ := fair_measure_reaches_goal (n := 2) σ hfair
    (fun t c c' => c' = step δ (σ t) (τ t) c) cfg hstep (fun _ => True) Gathered (measure δ)
    Witness
    (fun _ _ _ _ _ => trivial)
    (fun t c c' hg hs => by rw [hs]; exact gathered_step δ (σ t) (τ t) hg)
    (fun t c c' _ hs => by rw [hs]; exact measure_step_le hδ (σ t) (τ t) c)
    (fun c _ hn => witness_exists hn)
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
      rw [← Nat.add_assoc, hstep (T + d), gathered_step_pos _ _ _ (hT (T + d) (by omega)) i]
      exact ih i
  obtain ⟨d, rfl⟩ : ∃ d, t = T + d := ⟨t - T, by omega⟩
  rw [hfix d i]
  rcases fin_two i with rfl | rfl
  · rfl
  · exact (hT T le_rfl).symm

end MobilityMatters.Survey.Gathering.HeribanTwoLights
