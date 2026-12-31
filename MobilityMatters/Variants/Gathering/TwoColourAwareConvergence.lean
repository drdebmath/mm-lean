module

public import MobilityMatters.Variants.Gathering.TwoColourAwarePhasesA
public import MobilityMatters.Variants.Gathering.TwoColourAwarePhasesB
public import MobilityMatters.Common.FairMeasure

@[expose] public section

/-!
# Algorithm 1 under local awareness gathers from every onLDS start

Source: Terai2023Gathering, Lemmas 9--14 and the proof of Theorem 5 restricted
to Algorithm 1 (PDF pp. 17--20), under **local awareness** (the paper's
local-unaware reading fails, `TwoColourCounterexample.lean`).  The paper argues
along its transition diagram (Figure 3): every cycle shortens the LDS by `δ`
or `2δ` or lowers the number of A robots at the endpoints.  Here the argument
is a single lexicographic measure (`measure`) that never increases along a
round and strictly decreases when a *witness* robot is activated; a fair
schedule activates it, so the measure cannot stay constant unless the
configuration is gathered (`Common/FairMeasure.lean`).

| Source item | Lean declaration | Status |
|---|---|---|
| the invariant of Figure 3 is kept by every round | `inv_step` | PROVED |
| no round raises the measure | `measure_step_le` | PROVED |
| a gathered configuration stays gathered at the same point | `gathered_step_pos` | PROVED |
| a non-gathered configuration has a witness | `witness_exists` | PROVED |
| a witness survives a round that keeps the measure | `witness_stable` | PROVED |
| an active witness lowers the measure (Lemmas 9--14, the `-δ`, `-2δ`, `#A` edges) | `witness_progress` | PROVED |
| onLDS all-A starts satisfy the invariant (input of Algorithm 1) | `inv_of_allA_segment` | PROVED |
| every fair execution of the local-aware rule gathers | `aware_gathers`, `aware_gathers_of_allA` | PROVED |
| Lemma 8 (ElectOneLDS reduction) and Theorem 5 from arbitrary starts | none | NOT STATED |
-/

namespace MobilityMatters.Variants.Gathering.TwoColourProgram

open Classical MobilityMatters MobilityMatters.Plane MobilityMatters.Schedule

variable {n : ℕ} [NeZero n]

section OneRound

variable {δ : ℝ} (hδ : 0 < δ) {act : Set (Fin n)} {τ : Fin n → ℝ} {cfg cfg' : Config n}
  (hInv : Inv cfg) (hs : IsAwareStep δ act τ cfg cfg')
include hδ hInv hs

/-- Every round keeps the invariant. -/
theorem inv_step : Inv cfg' := by
  rcases phase_cases hInv with h | h | h | h | h | h
  · exact inv_step_gathered hδ hInv h hs
  · exact inv_step_allA3 hδ hInv h hs
  · exact inv_step_AA hδ hInv h hs
  · exact inv_step_allB hδ hInv h hs
  · exact inv_step_oneA hδ hInv h hs
  · exact inv_step_twoA hδ hInv h hs

/-- No round raises the measure. -/
theorem measure_step_le : measure δ cfg' ≤ measure δ cfg := by
  rcases phase_cases hInv with h | h | h | h | h | h
  · exact measure_le_gathered hδ hInv h hs
  · exact measure_le_allA3 hδ hInv h hs
  · exact measure_le_AA hδ hInv h hs
  · exact measure_le_allB hδ hInv h hs
  · exact measure_le_oneA hδ hInv h hs
  · exact measure_le_twoA hδ hInv h hs

/-- A witness survives a round that keeps the measure. -/
theorem witness_stable {i : Fin n} (hw : Witness cfg i) (heq : measure δ cfg' = measure δ cfg) :
    Witness cfg' i := by
  rcases phase_cases hInv with h | h | h | h | h | h
  · exact absurd hw (by simp [Witness, h])
  · exact witness_stable_allA3 hδ hInv h hs hw heq
  · exact witness_stable_AA hδ hInv h hs hw heq
  · exact witness_stable_allB hδ hInv h hs hw heq
  · exact witness_stable_oneA hδ hInv h hs hw heq
  · exact witness_stable_twoA hδ hInv h hs hw heq

/-- An active witness lowers the measure. -/
theorem witness_progress {i : Fin n} (hw : Witness cfg i) (hi : i ∈ act) :
    measure δ cfg' < measure δ cfg := by
  rcases phase_cases hInv with h | h | h | h | h | h
  · exact absurd hw (by simp [Witness, h])
  · exact witness_progress_allA3 hδ hInv h hs hw hi
  · exact witness_progress_AA hδ hInv h hs hw hi
  · exact witness_progress_allB hδ hInv h hs hw hi
  · exact witness_progress_oneA hδ hInv h hs hw hi
  · exact witness_progress_twoA hδ hInv h hs hw hi

end OneRound

/-- A non-gathered configuration has a witness. -/
theorem witness_exists {cfg : Config n} (hInv : Inv cfg) (hng : ¬ Gathered cfg) :
    ∃ i, Witness cfg i := by
  rcases phase_cases hInv with h | h | h | h | h | h
  · exact absurd h hng
  · exact witness_exists_allA3 one_pos hInv h (awareStep_isAwareStep 1 ∅ (fun _ => 1) cfg) hng
  · exact witness_exists_AA one_pos hInv h (awareStep_isAwareStep 1 ∅ (fun _ => 1) cfg) hng
  · exact witness_exists_allB one_pos hInv h (awareStep_isAwareStep 1 ∅ (fun _ => 1) cfg) hng
  · exact witness_exists_oneA one_pos hInv h (awareStep_isAwareStep 1 ∅ (fun _ => 1) cfg) hng
  · exact witness_exists_twoA one_pos hInv h (awareStep_isAwareStep 1 ∅ (fun _ => 1) cfg) hng

/-- A gathered configuration stays gathered, at the same point. -/
theorem gathered_step_pos {δ : ℝ} (hδ : 0 < δ) {act : Set (Fin n)} {τ : Fin n → ℝ}
    {cfg cfg' : Config n} (hInv : Inv cfg) (hs : IsAwareStep δ act τ cfg cfg') (hg : Gathered cfg)
    (i : Fin n) : (cfg' i).1 = (cfg i).1 :=
  gathered_step hδ hInv hg hs i

/-- An all-A configuration on a segment satisfies the invariant: the input
promise of Algorithm 1 (onLDS, all robots A). -/
theorem inv_of_allA_segment {cfg : Config n} (hA : ∀ i, (cfg i).2 = A) {p q : P}
    (hseg : ∀ i, (cfg i).1 ∈ segment ℝ p q) : Inv cfg := by
  refine ⟨?_, Or.inl ?_⟩
  · have hs : ∀ x ∈ seenSet cfg, x ∈ segment ℝ p q := by
      intro x hx
      obtain ⟨j, rfl⟩ := (mem_seenSet_iff cfg x).mp hx
      exact hseg j
    exact isLongestPair_spans hs (ends_isLongestPair cfg)
  · rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨j, hj, -⟩ := (mem_support_iff cfg B x).mp hx
    rw [hA j] at hj
    exact absurd hj (by decide)

/-- **Lemmas 9--14 under local awareness.**  Every fair execution of Algorithm 1
with non-rigid moves of minimum `δ`, from a configuration satisfying the
invariant, gathers all robots at one point and keeps them there. -/
theorem aware_gathers {σ : RoundSchedule (Fin n)} (hfair : σ.Fair) {δ : ℝ} (hδ : 0 < δ)
    (cfg : ℕ → Config n) (τ : ℕ → Fin n → ℝ)
    (hstep : ∀ t, IsAwareStep δ (σ t) (τ t) (cfg t) (cfg (t + 1))) (h0 : Inv (cfg 0)) :
    ∃ T g, ∀ t ≥ T, ∀ i, (cfg t i).1 = g := by
  have hinv : ∀ t, Inv (cfg t) := by
    intro t
    induction t with
    | zero => exact h0
    | succ t ih => exact inv_step hδ ih (hstep t)
  obtain ⟨T, hT'⟩ := fair_measure_reaches_goal σ hfair
    (fun t c c' => IsAwareStep δ (σ t) (τ t) c c') cfg hstep Inv
    (fun c => Inv c ∧ Gathered c) (measure δ) Witness
    (fun _ c c' hc hs => inv_step hδ hc hs)
    (fun _ c c' hg hs => ⟨inv_step hδ hg.1 hs, by
      obtain ⟨g, hg'⟩ := hg.2
      exact ⟨g, fun i => by rw [gathered_step_pos hδ hg.1 hs ⟨g, hg'⟩ i, hg' i]⟩⟩)
    (fun _ c c' hc hs => measure_step_le hδ hc hs)
    (fun c hc hng => witness_exists hc fun hg => hng ⟨hc, hg⟩)
    (fun _ c c' i hc hw hs heq => witness_stable hδ hc hs hw heq)
    (fun _ c c' i hc hw hi hs => witness_progress hδ hc hs hw hi)
    h0
  have hT : ∀ t ≥ T, Gathered (cfg t) := fun t ht => (hT' t ht).2
  refine ⟨T, (cfg T ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩).1, ?_⟩
  have hfix : ∀ d i, (cfg (T + d) i).1 = (cfg T ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩).1 := by
    intro d
    induction d with
    | zero =>
      intro i
      obtain ⟨g, hg⟩ := hT T le_rfl
      simp only [Nat.add_zero]
      rw [hg i, hg]
    | succ d ih =>
      intro i
      rw [show T + (d + 1) = (T + d) + 1 by omega,
        gathered_step_pos hδ (hinv (T + d)) (hstep (T + d)) (hT (T + d) (by omega)) i]
      exact ih i
  intro t ht i
  have := hfix (t - T) i
  rwa [Nat.add_sub_of_le ht] at this

/-- Algorithm 1 under local awareness, from its input: an onLDS configuration
(all positions on one segment) with all lights A. -/
theorem aware_gathers_of_allA {σ : RoundSchedule (Fin n)} (hfair : σ.Fair) {δ : ℝ} (hδ : 0 < δ)
    (cfg : ℕ → Config n) (τ : ℕ → Fin n → ℝ)
    (hstep : ∀ t, IsAwareStep δ (σ t) (τ t) (cfg t) (cfg (t + 1)))
    (hA : ∀ i, (cfg 0 i).2 = A) {p q : P} (hseg : ∀ i, (cfg 0 i).1 ∈ segment ℝ p q) :
    ∃ T g, ∀ t ≥ T, ∀ i, (cfg t i).1 = g :=
  aware_gathers hfair hδ cfg τ hstep (inv_of_allA_segment hA hseg)

end MobilityMatters.Variants.Gathering.TwoColourProgram
