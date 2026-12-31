module

public import MobilityMatters.Survey.PatternFormation.ProbabilisticRows

@[expose] public section

/-!
# Pattern formation, `randomized` variant: the restated Bramas rows are refuted (hub task #930)

Source: [Bramas2016Probabilistic] Theorem 1 (§3 p.4): for `n ≥ 5` robots at distinct positions,
fair ASYNC, non-rigid moves, one random bit per cycle, there is an algorithm that forms, with
probability one, **the pattern `F` given to the robots as input** (p.3: "the robots receive a
multiset"), every `F` that is not a single point.  Dispute kept: [Cicerone2019Asynchronous] p.1
reports the proof of Theorem 1 not correct (hub task #308).

The hand-written restatements `ProbabilisticRows.bramas_thm1_statement` and
`ProbabilisticRows.bramas_zero_colours_statement` (hub task #1415) quantify **one** program
`A : CurveProgram .none` before the pattern `F`, and a curve program's view contains no `F`.
So the run `posRun A adv s ω` does not depend on `F`, and for a fixed start, adversary and
coin outcome it would have to stop at a configuration similar to two non-similar patterns.

Lean counterexample (same model, `n = 5`, the serial adversary `serialAdv 4`, `δ = 1`):
the five distinct collinear points `fiveTarget` and the multiset `dupTarget = {0,0,0,0,e₁}`
(not a gathering) are both admitted targets for the start `fivePts`; on the (non-empty)
intersection of the two probability-one sets the stopped configuration is the image of
`fiveTarget` under an injective similarity (no repeated point) and an image of `dupTarget`
(a repeated point): contradiction.

| source row | Lean | status |
|---|---|---|
| `obligation_Bramas2016Probabilistic_randomized_0` (restated) | `not_bramas_thm1_statement` | REFUTED (statement defect: `F` not given to the program; not a refutation of the source) |
| `obligation_optimal_colours_randomized` (restated) | `not_bramas_zero_colours_statement` | REFUTED (same) |
| D2 oblivious variant | `not_bramas_thm1_oblivious_statement` | REFUTED (same) |
-/

namespace MobilityMatters.Survey.PatternFormation.RandomizedRemaining

open MeasureTheory
open MobilityMatters.Common
open MobilityMatters.Plane
open MobilityMatters.Specs
open MobilityMatters.Assemble.Plane.AsyncCoinRuns
open MobilityMatters.Assemble.Plane.CoinRuns (coinLaw ProbOne)
open MobilityMatters.Survey.PatternFormation.ProbabilisticRows

noncomputable section

/-- The first unit vector. -/
def eOne : P := EuclideanSpace.single 0 1

/-- `eOne`, the first unit vector, is not the zero vector: evaluating at coordinate 0 gives `1 ≠ 0`.  Used in `startB_dup` to show `dupTarget` is not a single point (not a gathering): if `0` and `eOne` were both the unique element of `dupTarget.toFinset`, they would be equal, contradicting `eOne ≠ 0`. -/
theorem eOne_ne_zero : eOne ≠ 0 := by
  intro h0
  have := congrArg (fun v : P => v 0) h0
  simp [eOne] at this

/-- A five-point pattern with a fourfold point: not a gathering, not duplicate-free. -/
def dupTarget : Multiset P := 0 ::ₘ 0 ::ₘ 0 ::ₘ 0 ::ₘ {eOne}

/-- The fourfold point `dupTarget = 0,0,0,0,eOne` is not a duplicate-free multiset: `0` occurs four times.  This is the non-nodup target used in the refutation of the restated Bramas theorem. -/
theorem dupTarget_not_nodup : ¬ dupTarget.Nodup := by
  simp [dupTarget]

/-- `dupTarget` satisfies the `StartB` premise (`5 ≤ k`, injective starts, `card = 5`, not a gathering): the points are distinct (`fivePts` is injective), the multiset has 5 elements, and it is not a single point (it contains both `0` and `eOne`, which are distinct).  This is the target on which the refutation hinges. -/
theorem startB_dup : StartB 5 fivePts dupTarget := by
  refine ⟨le_rfl, fivePts_injective, by simp [dupTarget], fun h => ?_⟩
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h.2
  have h0 : (0 : P) ∈ dupTarget.toFinset := by simp [dupTarget]
  have h1 : eOne ∈ dupTarget.toFinset := by simp [dupTarget]
  rw [ha, Finset.mem_singleton] at h0 h1
  exact eOne_ne_zero (h1.trans h0.symm)

/-- Every similarity is injective: if `σ x = σ y` then `dist x y = 0` (the scale factor is nonzero), hence `x = y`.  Used to transport duplicate-freeness along the similarity in the refutation. -/
theorem isSimilarity_injective {σ : P → P} (h : IsSimilarity σ) : Function.Injective σ := by
  obtain ⟨r, hr, hd⟩ := h
  intro x y hxy
  have h1 := hd x y
  rw [hxy, dist_self] at h1
  have h2 : dist x y = 0 := by
    rcases mul_eq_zero.1 h1.symm with h | h
    · exact absurd h hr.ne'
    · exact h
  exact dist_eq_zero.1 h2

theorem similar_of_goalTerminating {k : ℕ} {c : ℕ → Config k} {F : Multiset P}
    (h : GoalTerminating c F) : ∃ T, ∀ t ≥ T, SimilarTo (c t) F := by
  obtain ⟨T, hs, hF⟩ := h
  refine ⟨T, fun t ht => ?_⟩
  have : c t = c T := funext fun i => hs i t ht
  rw [this]
  exact hF

/-- **No pattern-oblivious program**: no curve program forms, with probability one against the
serial adversary from `fivePts`, both `fiveTarget` and `dupTarget`. -/
theorem no_program_forms_both (A : CurveProgram .none)
    (hA : ∀ F, StartB 5 fivePts F →
      ProbOne (coinLaw 5) (fun ω => GoalTerminating (posRun A (serialAdv 4) fivePts ω) F)) :
    False := by
  obtain ⟨S1, hS1, hμ1, hG1⟩ := hA fiveTarget startB_five
  obtain ⟨S2, hS2, hμ2, hG2⟩ := hA dupTarget startB_dup
  have hne : (S1 ∩ S2).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro hem
    have hdis : Disjoint S1 S2 := Set.disjoint_iff_inter_eq_empty.2 hem
    have hu : coinLaw 5 (S1 ∪ S2) = coinLaw 5 S1 + coinLaw 5 S2 := measure_union hdis hS2
    have hle : coinLaw 5 (S1 ∪ S2) ≤ 1 := prob_le_one
    rw [hu, hμ1, hμ2, one_add_one_eq_two] at hle
    exact absurd hle (not_le.2 ENNReal.one_lt_two)
  obtain ⟨ω, h1, h2⟩ := hne
  obtain ⟨T1, hT1⟩ := similar_of_goalTerminating (hG1 ω h1)
  obtain ⟨T2, hT2⟩ := similar_of_goalTerminating (hG2 ω h2)
  obtain ⟨σ1, hσ1, he1⟩ := hT1 (max T1 T2) (le_max_left _ _)
  obtain ⟨σ2, -, he2⟩ := hT2 (max T1 T2) (le_max_right _ _)
  apply dupTarget_not_nodup
  have hnd : (fiveTarget.map σ1).Nodup := fiveTarget_nodup.map (isSimilarity_injective hσ1)
  rw [← he1, he2] at hnd
  exact hnd.of_map σ2

/-- **The restated [Bramas2016Probabilistic] Theorem 1 is false** as stated in
`ProbabilisticRows` (the program is chosen before, and never sees, the pattern).  This refutes
the restatement, not the source theorem (whose proof [Cicerone2019Asynchronous] p.1 disputes). -/
theorem not_bramas_thm1_statement : ¬ bramas_thm1_statement := by
  rintro ⟨A, -, hA⟩
  exact no_program_forms_both A fun F hF =>
    hA 5 fivePts F 1 hF (serialAdv 4) (admBramas_serial A fivePts one_pos)

/-- **The restated zero-colour row is false** (it is the same statement). -/
theorem not_bramas_zero_colours_statement : ¬ bramas_zero_colours_statement :=
  not_bramas_thm1_statement

/-- The D2 oblivious variant is false for the same reason (the serial adversary is oblivious). -/
theorem not_bramas_thm1_oblivious_statement : ¬ bramas_thm1_oblivious_statement := by
  rintro ⟨A, -, hA⟩
  exact no_program_forms_both A fun F hF =>
    hA 5 fivePts F 1 hF (serialAdv 4) (admBramasOblivious_serial A fivePts one_pos)

end

end MobilityMatters.Survey.PatternFormation.RandomizedRemaining
