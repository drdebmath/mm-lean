module

public import MobilityMatters.Survey.EvacuationLine

@[expose] public section

/-!
# The opposite-exit lower bound for two actual runs

Only the supplied runs and their actual nonnegative hit times are used. No
extension to other exit instances or attainment of the first hit is assumed.
-/

namespace MobilityMatters.Survey.EvacuationLine.TwoRunLower

open MobilityMatters.Search
open MobilityMatters.Specs

/-- Two runs with opposite exits at common positive distance from every start
require ratio at least three if they agree before either exit is reached. -/
theorem ratio_ge_three {X : Type*} [PseudoMetricSpace X]
    {k : ℕ} (hk : 0 < k)
    {p m : Fin k → ℝ → X} {o : Fin k → X}
    {ep em : X} {T d : ℝ} (hd : 0 < d)
    (hstartP : ∀ i, p i 0 = o i)
    (hstartM : ∀ i, m i 0 = o i)
    (hspeedP : ∀ i, SpeedBounded 1 (p i))
    (hspeedM : ∀ i, SpeedBounded 1 (m i))
    (hagree : ∀ t, ¬ Reached p ep t → ¬ Reached m em t →
      ∀ i, p i t = m i t)
    (hdplus : ∀ i, dist (o i) ep = d)
    (hdminus : ∀ i, dist (o i) em = d)
    (hdist : dist ep em = 2 * d)
    (hplus : ∀ i, ∃ t, 0 ≤ t ∧ t ≤ T * d ∧ p i t = ep)
    (hminus : ∀ i, ∃ t, 0 ≤ t ∧ t ≤ T * d ∧ m i t = em) :
    3 ≤ T := by
  have hhitplus : ∀ (i : Fin k) {s : ℝ},
      0 ≤ s → p i s = ep → d ≤ s := by
    intro i s hs0 hs
    have h := hspeedP i 0 s (by norm_num) hs0
    simpa only [hstartP i, hs, hdplus i, one_mul, sub_zero] using h
  have hhitminus : ∀ (i : Fin k) {s : ℝ},
      0 ≤ s → m i s = em → d ≤ s := by
    intro i s hs0 hs
    have h := hspeedM i 0 s (by norm_num) hs0
    simpa only [hstartM i, hs, hdminus i, one_mul, sub_zero] using h

  let i₀ : Fin k := ⟨0, hk⟩
  obtain ⟨u₀, hu₀0, hu₀T, hu₀⟩ := hplus i₀
  have hu₀d : d ≤ u₀ := hhitplus i₀ hu₀0 hu₀
  have hdBudget : d ≤ T * d := le_trans hu₀d hu₀T

  -- The union of the two actual nonnegative hit sets.
  let H : Set ℝ := {s | 0 ≤ s ∧ ∃ i, p i s = ep ∨ m i s = em}
  have hHne : H.Nonempty := ⟨u₀, hu₀0, i₀, Or.inl hu₀⟩
  have hHlower : ∀ {s : ℝ}, s ∈ H → d ≤ s := by
    intro s hs
    obtain ⟨hs0, i, hi⟩ := hs
    rcases hi with hi | hi
    · exact hhitplus i hs0 hi
    · exact hhitminus i hs0 hi
  have hHbdd : BddBelow H := ⟨d, fun _ hs => hHlower hs⟩
  let a : ℝ := sInf H
  have had : d ≤ a := le_csInf hHne (fun _ hs => hHlower hs)
  have ha_le : ∀ {s : ℝ}, s ∈ H → a ≤ s := by
    intro s hs
    exact csInf_le hHbdd hs

  by_contra hT
  have hTlt : T < 3 := lt_of_not_ge hT
  let ε : ℝ := d * (3 - T) / 4
  have hε : 0 < ε := by
    dsimp only [ε]
    exact div_pos (mul_pos hd (sub_pos.mpr hTlt)) (by norm_num)
  have hεsmall : ε ≤ d / 2 := by
    dsimp only [ε]
    nlinarith [hdBudget]
  let t : ℝ := a - ε
  have ht0 : 0 ≤ t := by dsimp only [t]; linarith
  have hta : t < a := by dsimp only [t]; linarith

  have hnotplus : ¬ Reached p ep t := by
    rintro ⟨i, s, hs0, hst, hs⟩
    have has : a ≤ s := ha_le ⟨hs0, i, Or.inl hs⟩
    linarith
  have hnotminus : ¬ Reached m em t := by
    rintro ⟨i, s, hs0, hst, hs⟩
    have has : a ≤ s := ha_le ⟨hs0, i, Or.inr hs⟩
    linarith

  -- Approximate the infimum from above, without assuming an earliest hit.
  obtain ⟨u, huH, hunear⟩ :=
    exists_lt_of_csInf_lt hHne (lt_add_of_pos_right a hε)
  have hau : a ≤ u := ha_le huH
  obtain ⟨hu0, i, hi⟩ := huH
  have htu : t ≤ u := le_trans (le_of_lt hta) hau
  have heq : p i t = m i t := hagree t hnotplus hnotminus i

  have hsep : ∃ v : ℝ, v ≤ T * d ∧ 2 * d ≤ u + v - 2 * t := by
    rcases hi with hi | hi
    · obtain ⟨v, hv0, hvT, hv⟩ := hminus i
      have hav : a ≤ v := ha_le ⟨hv0, i, Or.inr hv⟩
      have htv : t ≤ v := le_trans (le_of_lt hta) hav
      have hs := hspeedP i t u ht0 htu
      have hvsp := hspeedM i t v ht0 htv
      rw [one_mul, hi] at hs
      rw [one_mul, hv, ← heq] at hvsp
      have htriangle := dist_triangle ep (p i t) em
      rw [hdist, dist_comm ep (p i t)] at htriangle
      refine ⟨v, hvT, ?_⟩
      linarith
    · obtain ⟨v, hv0, hvT, hv⟩ := hplus i
      have hav : a ≤ v := ha_le ⟨hv0, i, Or.inl hv⟩
      have htv : t ≤ v := le_trans (le_of_lt hta) hav
      have hs := hspeedM i t u ht0 htu
      have hvsp := hspeedP i t v ht0 htv
      rw [one_mul, hi, ← heq] at hs
      rw [one_mul, hv] at hvsp
      have htriangle := dist_triangle ep (p i t) em
      rw [hdist, dist_comm ep (p i t)] at htriangle
      refine ⟨v, hvT, ?_⟩
      linarith
  obtain ⟨v, hvT, hseparation⟩ := hsep
  have hbad : 3 * d < T * d + 3 * ε := by
    dsimp only [t] at hseparation
    linarith
  dsimp only [ε] at hbad hε
  nlinarith

end MobilityMatters.Survey.EvacuationLine.TwoRunLower
