module

public import MobilityMatters.Techniques.ExplorationSequences.Flow
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-!
# Finite counting tools for the W9 polynomial schedule design

Only the final union-bound step is proved here.  In particular, this module does not yet
construct a polynomial schedule or discharge the labelled exploration row.  The missing
finite hitting estimate and its proposed proof are described in
`proof/collision-free-polynomial-schedule-design.md`.
-/

namespace MobilityMatters.Survey.CollisionFreeExploration.PolynomialCover

open scoped BigOperators

/-- A finite union of bad sets whose total cardinality is smaller than the sample space
leaves at least one sample outside every bad set. -/
theorem exists_avoiding_of_sum_card_lt {I Ω : Type*} [Fintype I] [Fintype Ω]
    (bad : I → Finset Ω) (h : (∑ i, (bad i).card) < Fintype.card Ω) :
    ∃ ω : Ω, ∀ i, ω ∉ bad i := by
  classical
  by_contra hn
  have hc : (Finset.univ : Finset Ω) ⊆ Finset.univ.biUnion bad := by
    intro ω _
    have hi : ∃ i, ω ∈ bad i := by
      by_contra hi
      exact hn ⟨ω, by simpa using hi⟩
    obtain ⟨i, hi⟩ := hi
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hi⟩
  have hle : Fintype.card Ω ≤ ∑ i, (bad i).card :=
    (Finset.card_le_card hc).trans Finset.card_biUnion_le
  exact (not_lt_of_ge hle) h

/-- Division-free finite union bound: if each bad set occupies at most `1/K` of the
sample space and there are fewer than `K` bad sets, some sample avoids all of them. -/
theorem exists_avoiding_of_scaled_card_le {I Ω : Type*} [Fintype I] [Fintype Ω]
    [Nonempty Ω] (bad : I → Finset Ω) (K : ℕ)
    (hbad : ∀ i, K * (bad i).card ≤ Fintype.card Ω) (hI : Fintype.card I < K) :
    ∃ ω : Ω, ∀ i, ω ∉ bad i := by
  classical
  apply exists_avoiding_of_sum_card_lt bad
  have hsum : K * (∑ i, (bad i).card) ≤ Fintype.card I * Fintype.card Ω := by
    calc
      K * (∑ i, (bad i).card) = ∑ i, K * (bad i).card := Finset.mul_sum ..
      _ ≤ ∑ _ : I, Fintype.card Ω := Finset.sum_le_sum fun i _ => hbad i
      _ = Fintype.card I * Fintype.card Ω := by simp
  have hlt : Fintype.card I * Fintype.card Ω < K * Fintype.card Ω :=
    Nat.mul_lt_mul_of_pos_right hI Fintype.card_pos
  by_contra hn
  have hge : Fintype.card Ω ≤ ∑ i, (bad i).card := Nat.le_of_not_gt hn
  exact (not_lt_of_ge ((Nat.mul_le_mul_left K hge).trans hsum)) hlt

end MobilityMatters.Survey.CollisionFreeExploration.PolynomialCover
