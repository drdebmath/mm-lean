module

public import MobilityMatters.Basic

@[expose] public section

/-!
# The temporal rank argument for ring protocols

The algorithm-specific native proofs must establish each premise. This lemma
only supplies the well-founded temporal argument; it is not a source solver
or a substitute for preservation of cached commands and physical safety.
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRankProgress

/-- A natural rank cannot decrease at every physical change forever if
fairness rules out a constant configuration on every unsuccessful suffix. -/
theorem reaches_of_rank {α : Type*} (conf : ℕ → α) (rank : ℕ → ℕ)
    (success : ℕ → Prop)
    (nonincrease : ∀ t, ¬ success t → ¬ success (t+1) → rank (t+1) ≤ rank t)
    (decrease : ∀ t, ¬ success t → ¬ success (t+1) →
      conf (t+1) ≠ conf t → rank (t+1) < rank t)
    (fresh : ∀ T, (∀ u ≥ T, ¬ success u) → ∃ u ≥ T, conf u ≠ conf T) :
    ∃ t, success t := by
  classical
  by_contra hnone
  have hnever (t : ℕ) : ¬ success t := fun h => hnone ⟨t, h⟩
  have attained : ∃ m : ℕ, ∃ t, rank t = m := ⟨rank 0, 0, rfl⟩
  let m := Nat.find attained
  obtain ⟨T, hT⟩ := Nat.find_spec attained
  have minimal (t : ℕ) : m ≤ rank t := Nat.find_min' attained ⟨t, rfl⟩
  have stableRank (u : ℕ) (hu : T ≤ u) : rank u = m := by
    induction u, hu using Nat.le_induction with
    | base => exact hT
    | succ u hu ih =>
      have hle := nonincrease u (hnever u) (hnever (u+1))
      have hge := minimal (u+1)
      omega
  have stableConf (u : ℕ) (hu : T ≤ u) : conf u = conf T := by
    induction u, hu using Nat.le_induction with
    | base => rfl
    | succ u hu ih =>
      have same : conf (u+1) = conf u := by
        by_contra hchange
        have hs := decrease u (hnever u) (hnever (u+1)) hchange
        have hleft := stableRank (u+1) (by omega)
        have hright := stableRank u hu
        omega
      exact same.trans ih
  obtain ⟨u, hu, hchange⟩ := fresh T (fun u _ => hnever u)
  exact hchange (stableConf u hu)

/-- A stuttering unit-step counter is unbounded on every suffix when the
physical trace it indexes cannot become constant. -/
theorem counter_cofinal_of_physical_progress {α : Type*}
    (actual canonical : ℕ → α) (q : ℕ → ℕ)
    (representation : ∀ t, actual t = canonical (q t))
    (unitStep : ∀ t, q (t+1) = q t ∨ q (t+1) = q t + 1)
    (progress : ∀ T, ∃ u ≥ T, actual u ≠ actual T) :
    ∀ m T, ∃ u ≥ T, m ≤ q u := by
  have hmono : Monotone q := monotone_nat_of_le_succ (by
    intro t
    rcases unitStep t with h | h <;> omega)
  intro m
  induction m with
  | zero => intro T; exact ⟨T, le_rfl, Nat.zero_le _⟩
  | succ m ih =>
    intro T
    obtain ⟨u, hu, hm⟩ := ih T
    obtain ⟨v, hv, hchange⟩ := progress u
    have hne : q v ≠ q u := by
      intro heq
      apply hchange
      rw [representation v, representation u, heq]
    have hle := hmono hv
    exact ⟨v, hu.trans hv, by omega⟩

/-- The first threshold crossing of a counter with increments at most one
hits the threshold exactly, even after an arbitrary time. -/
theorem hits_after_of_unit_steps (q : ℕ → ℕ)
    (unitStep : ∀ t, q (t+1) = q t ∨ q (t+1) = q t + 1)
    (cofinal : ∀ m T, ∃ u ≥ T, m ≤ q u)
    (T s : ℕ) (hs : q T ≤ s) : ∃ u ≥ T, q u = s := by
  have reaches : ∃ k, s ≤ q (T+k) := by
    obtain ⟨u, hu, hqu⟩ := cofinal s T
    exact ⟨u-T, by simpa [Nat.add_sub_of_le hu] using hqu⟩
  have hit : ∀ k, s ≤ q (T+k) → ∃ u ≥ T, q u = s := by
    intro k
    induction k with
    | zero =>
      intro hk
      exact ⟨T, le_rfl, Nat.le_antisymm hs (by simpa using hk)⟩
    | succ k ih =>
      intro hk
      by_cases hprev : s ≤ q (T+k)
      · exact ih hprev
      · have hup : q (T+(k+1)) ≤ q (T+k)+1 := by
          have h := unitStep (T+k)
          change q (T+(k+1)) = q (T+k) ∨ q (T+(k+1)) = q (T+k)+1 at h
          rcases h with h | h <;> omega
        exact ⟨T+(k+1), by omega, by omega⟩
  obtain ⟨k, hk⟩ := reaches
  exact hit k hk

/-- Recurrent canonical configurations remain recurrent under an actual
fair stuttering execution. Protocol proofs must derive the representation,
unit steps and physical progress from their native transitions. -/
theorem recurrent_of_unit_retiming {α : Type*}
    (actual canonical : ℕ → α) (q : ℕ → ℕ)
    (representation : ∀ t, actual t = canonical (q t))
    (unitStep : ∀ t, q (t+1) = q t ∨ q (t+1) = q t + 1)
    (progress : ∀ T, ∃ u ≥ T, actual u ≠ actual T)
    (P : α → Prop) (recurs : ∀ m, ∃ s ≥ m, P (canonical s)) :
    ∀ T, ∃ u ≥ T, P (actual u) := by
  intro T
  obtain ⟨s, hs, hP⟩ := recurs (q T)
  obtain ⟨u, hu, hq⟩ := hits_after_of_unit_steps q unitStep
    (counter_cofinal_of_physical_progress actual canonical q representation unitStep progress) T s hs
  refine ⟨u, hu, ?_⟩
  rw [representation u, hq]
  exact hP

end MobilityMatters.Survey.ObliviousExploration.RingRankProgress
