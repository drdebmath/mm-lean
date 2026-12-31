module

public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesGrowth

@[expose] public section

/-!
# Online exploration, variant `estimates`: shared plan lemma of the door rows

Hub task #7748.  One proof of the lemma that `EstimatesDoorCuts` (`doorCuts_seq`) and `EstimatesDoorGrowth` (`doorGrowth_seq`) both state: two plans one after the other, the second one depending on the weights at all nodes that the first one visits.  No new claim.

| Source | Lean | Status |
|---|---|---|
| (none) two plans one after the other | `doorDup_seq` | PROVED (hypotheses: the two plans) |
-/

namespace MobilityMatters.Survey.OnlineExploration.DupDoorcutsSeq

open MobilityMatters.Assemble.WeightEstimates
open MobilityMatters.Survey.OnlineExploration.RowsEstimates
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesLowTheta
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesBranches
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesModes
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesChords
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesLooks
open MobilityMatters.Survey.OnlineExploration.EstimatesGames
open MobilityMatters.Survey.OnlineExploration.EstimatesNested
open MobilityMatters.Survey.OnlineExploration.EstimatesGrowth

section Seq

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {Kn : (Sym2 V → ℝ) → Prop} {a b c : V} {U U₁ U₂ : Finset V} {C C₁ : (Sym2 V → ℝ) → ℝ}

/-- **Two plans one after the other**: the second one may depend on the weights at all nodes that the first one visits. -/
theorem doorDup_seq (h1 : GrowthPlan G B Kn a b U₁ C₁)
    (h2 : ∀ ν : Sym2 V → ℝ, GrowthPlan G B (fun w => Kn w ∧ ∀ e, (∃ v ∈ U₁, v ∈ e) → w e = ν e) b c U₂ fun w => C w - C₁ w) (hU : ∀ v ∈ U, v ∈ U₁ ∨ v ∈ U₂) :
    GrowthPlan G B Kn a c U C := by
  classical
  obtain ⟨W, w1, w2⟩ := h1
  choose T t1 t2 using h2
  obtain ⟨N, hN⟩ : ∃ N : (Sym2 V → ℝ) → Sym2 V → ℝ, ∀ w, N w = fun e => if ∃ v ∈ U₁, v ∈ e then w e else 0 := ⟨_, fun _ => rfl⟩
  refine ⟨fun w => (W w).dropLast ++ T (N w) w, ?_, fun w => ⟨(w2 w).1.glue (t2 _ w).1, fun v hv => ?_, fun hw => ?_⟩⟩
  · have pre : ∀ w, W w <+: (W w).dropLast ++ T (N w) w := fun w => by
      obtain ⟨A, T', h1, -, h3⟩ := looks_glue (w2 w).1.last (t2 (N w) w).1.head
      rw [h3]; nth_rw 1 [h1]; exact ⟨T', by simp⟩
    intro w w'
    rcases w1 w w' with h | ⟨q, E, h1, h2, h3, h4⟩
    · by_cases hall : ∀ e, (∃ v ∈ U₁, v ∈ e) → w e = w' e
      · have hs : N w = N w' := by
          rw [hN, hN]; funext e
          split_ifs with he
          · exact hall e he
          · rfl
        rcases t1 (N w) w w' with h' | ⟨q, E, h1, h2, ⟨x, hx, hxE⟩, h4⟩
        · left; simp only [← hs, h', h]
        · right
          refine ⟨(W w).dropLast ++ q, E, (List.prefix_append_right_inj _).2 h1, ?_, ⟨x, List.mem_append_right _ hx, hxE⟩, h4⟩
          simp only [← hs, ← h]; exact (List.prefix_append_right_inj _).2 h2
      · push Not at hall
        obtain ⟨E, ⟨v, hv, h2⟩, h3⟩ := hall
        exact Or.inr ⟨W w, E, pre w, (h ▸ List.prefix_rfl : W w <+: W w').trans (pre w'), ⟨v, (w2 w).2.1 v hv, h2⟩, h3⟩
    · exact Or.inr ⟨q, E, h1.trans (pre w), h2.trans (pre w'), h3, h4⟩
  · rw [looks_glue_mem (w2 w).1.last (t2 _ w).1.head]
    exact (hU v hv).imp ((w2 w).2.1 v) ((t2 _ w).2.1 v)
  · rw [looks_glue_weight w (w2 w).1.last (t2 _ w).1.head]
    have e1 := (w2 w).2.2 hw
    have e2 := (t2 (N w) w).2.2 ⟨hw, fun e he => by rw [hN]; exact (ite_eq_left he).symm⟩
    linarith

end Seq

end MobilityMatters.Survey.OnlineExploration.DupDoorcutsSeq
