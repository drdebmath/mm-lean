module

public import MobilityMatters.Variants.Gathering.ThreeColourPhases

@[expose] public section

/-!
# A C marker is created at one common point

This is a reachability invariant of the actual global branch table, not an
assumption on the algorithm.  Initially every robot has colour A.  Whenever
the rule first creates colour C, every newly created C is at the centre of
the same B support.  The C phase then preserves that point.
-/

namespace MobilityMatters.Survey.Gathering.ThreeColourReachability

open Classical MobilityMatters.Plane MobilityMatters.Schedule
open MobilityMatters.Variants.Gathering.ThreeColourWitness
open MobilityMatters.Variants.Gathering.ThreeColourPhases

theorem step_creates_C_at_centre {cfg : Config}
    (hn : ∀ i, (cfg i).2 ≠ C) (active : Set (Fin 3)) (τ : Fin 3 → ℝ)
    (i : Fin 3) (hi : (globalStep active τ cfg i).2 = C) :
    (globalStep active τ cfg i).1 = centre (support cfg B) := by
  have hc : ¬ (support cfg C).Nonempty := by
    rintro ⟨p, hp⟩
    obtain ⟨j, hj, _⟩ := Finset.mem_image.mp hp
    exact hn j (Finset.mem_filter.mp hj).2
  have hBC : B ≠ C := by decide
  have hAC : A ≠ C := by decide
  by_cases hactive : i ∈ active
  · have hr : (globalRule cfg i).1 = C := by simpa [globalStep, hactive] using hi
    by_cases hb : support cfg B = ∅
    · simp only [globalRule, dite_eq_right hc, dite_eq_left hb] at hr
      exact (hBC hr).elim
    · by_cases ha : support cfg A = ∅
      · simp only [globalRule, dite_eq_right hc, dite_eq_right hb, dite_eq_left ha] at hr
        exact (hAC hr).elim
      · by_cases hiB : (cfg i).2 = B
        · simp only [globalRule, dite_eq_right hc, dite_eq_right hb, dite_eq_right ha, ite_eq_left hiB] at hr
          exact (hBC hr).elim
        · by_cases hiA : (cfg i).2 = A
          · by_cases hp : (cfg i).1 = centre (support cfg B)
            · have hri : globalRule cfg i = (C, (cfg i).1) := by
                simp only [globalRule, dite_eq_right hc, dite_eq_right hb, dite_eq_right ha,
                  ite_eq_right hiB, ite_eq_left hiA, ite_eq_left hp]
              simp only [globalStep, ite_eq_left hactive, hri]
              rw [stopPoint_eq_target_of_dist_le one_pos (by simp)]
              exact hp
            · simp only [globalRule, dite_eq_right hc, dite_eq_right hb, dite_eq_right ha, ite_eq_right hiB,
                ite_eq_left hiA, ite_eq_right hp] at hr
              exact (hAC hr).elim
          · have hown : (cfg i).2 = C := by
              simpa only [globalRule, dite_eq_right hc, dite_eq_right hb, dite_eq_right ha,
                ite_eq_right hiB, ite_eq_right hiA, Prod.fst] using hr
            exact (hn i hown).elim
  · exact (hn i (by simpa [globalStep, hactive] using hi)).elim

/-- Every reachable C support is empty or concentrated at one point. -/
theorem C_coherent (cfg : ℕ → Config) (σ : RoundSchedule (Fin 3))
    (τ : ℕ → Fin 3 → ℝ)
    (h0 : ∀ i, (cfg 0 i).2 = A)
    (hrec : ∀ t, cfg (t + 1) = globalStep (σ t) (τ t) (cfg t)) :
    ∀ t, ∃ g : P, ∀ i, (cfg t i).2 = C → (cfg t i).1 = g := by
  intro t
  induction t with
  | zero =>
      refine ⟨0, ?_⟩
      intro i hi
      have : A = C := (h0 i).symm.trans hi
      norm_num [A, C, colorA, colorC] at this
  | succ t ih =>
      by_cases hex : ∃ j, (cfg t j).2 = C
      · obtain ⟨g, hg⟩ := ih
        refine ⟨g, ?_⟩
        intro i hi
        have hr := globalRule_C_phase hex hg i
        by_cases ha : i ∈ σ t
        · have hc : (cfg t i).2 = C := by
            simpa [hrec t, globalStep, ha, hr.1] using hi
          have hp : (cfg t i).1 = g := hg i hc
          have hd : (globalRule (cfg t) i).2 = g := by simpa [hc, hp] using hr.2
          rw [hrec t]
          change (globalStep (σ t) (τ t) (cfg t) i).1 = g
          simp [globalStep, ha, hd, hp,
            stopPoint_eq_target_of_dist_le one_pos (p := g) (g := g) (by simp)]
        · have hc : (cfg t i).2 = C := by simpa [hrec t, globalStep, ha] using hi
          simpa [hrec t, globalStep, ha] using hg i hc
      · refine ⟨centre (support (cfg t) B), ?_⟩
        intro i hi
        rw [hrec t] at hi ⊢
        exact step_creates_C_at_centre (by simpa only [not_exists] using hex) _ _ i hi

end MobilityMatters.Survey.Gathering.ThreeColourReachability
