module

public import MobilityMatters.Plane.CommonTargetContraction
public import MobilityMatters.Common.Schedule

@[expose] public section

/-!
# Fair non-rigid motion captures a fixed target

Under a fair round schedule, every robot that repeatedly moves toward a fixed
target eventually reaches it and remains there.  The proof uses the actual
non-rigid stopping rule: each active move either reaches the target or travels
at least `δ` toward it.
-/

namespace MobilityMatters.Plane

open MobilityMatters.Schedule

/-- A non-rigid move toward `g` reduces the remaining distance by at least
`δ`, unless it reaches `g`. -/
theorem stopPoint_remaining_distance {p g : P} {τ δ : ℝ} (hδ : 0 < δ) :
    dist (stopPoint p g τ δ) g ≤ max (dist p g - δ) 0 := by
  by_cases hsmall : dist p g ≤ δ
  · rw [stopPoint_eq_target_of_dist_le hδ hsmall, dist_self]
    exact le_max_right _ _
  · have hlarge : δ < dist p g := lt_of_not_ge hsmall
    obtain ⟨r, hr0, hrr, hr⟩ := stopPoint_remaining_fraction τ hδ hlarge le_rfl
    rw [hr, dist_eq_norm]
    have hn : ‖g + r • (p - g) - g‖ = r * dist p g := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr0,
        dist_eq_norm, norm_sub_rev]
    rw [hn]
    have hdpos : 0 < dist p g := hδ.trans hlarge
    have hfrac : r * dist p g ≤ dist p g - δ := by
      have := mul_le_mul_of_nonneg_right hrr hdpos.le
      rw [sub_mul, one_mul, div_mul_cancel₀ _ hdpos.ne'] at this
      linarith
    calc
      r * dist p g ≤ dist p g - δ := hfrac
      _ ≤ max (dist p g - δ) 0 := le_max_left _ _

/-- Under a fair schedule, every robot moving toward a fixed target eventually
reaches that target and remains there. The recurrence specifies the actual
`stopPoint` move for active robots and unchanged positions for inactive robots. -/
theorem fair_fixed_target_capture {n : ℕ} (σ : RoundSchedule (Fin n))
    (hfair : σ.Fair) (cfg : ℕ → Fin n → P) (g : P) (τ : ℕ → Fin n → ℝ)
    {δ : ℝ} (hδ : 0 < δ)
    (hstep : ∀ t i,
      (i ∈ σ t → cfg (t + 1) i = stopPoint (cfg t i) g (τ t i) δ) ∧
      (i ∉ σ t → cfg (t + 1) i = cfg t i)) :
    ∃ T, ∀ t ≥ T, ∀ i, cfg t i = g := by
  classical
  have hrobot : ∀ i, ∃ T, ∀ t ≥ T, cfg t i = g := by
    intro i
    let d : ℕ → ℝ := fun t => dist (cfg t i) g
    have hnonneg (t : ℕ) : 0 ≤ d t := dist_nonneg
    have hmono : Antitone d := by
      apply antitone_nat_of_succ_le
      intro t
      by_cases ha : i ∈ σ t
      · change dist (cfg (t + 1) i) g ≤ dist (cfg t i) g
        rw [(hstep t i).1 ha]
        exact (stopPoint_remaining_distance hδ).trans
          (max_le (sub_le_self _ hδ.le) dist_nonneg)
      · change dist (cfg (t + 1) i) g ≤ dist (cfg t i) g
        rw [(hstep t i).2 ha]
    have hex : ∃ t, d t = 0 := by
      by_contra hn
      have hnever : ∀ t, d t ≠ 0 := by simpa only [not_exists] using hn
      have hdrop (t : ℕ) (ha : i ∈ σ t) : d (t + 1) ≤ d t - δ := by
        have hgt : δ < d t := by
          by_contra hnot
          have heq : cfg (t + 1) i = g := by
            rw [(hstep t i).1 ha]
            exact stopPoint_eq_target_of_dist_le hδ (le_of_not_gt hnot)
          exact hnever (t + 1) (by simp [d, heq])
        have hh := stopPoint_remaining_distance (p := cfg t i) (g := g)
          (τ := τ t i) hδ
        have hmax : max (d t - δ) 0 = d t - δ := max_eq_left (by linarith)
        change dist (cfg (t + 1) i) g ≤ d t - δ
        rw [(hstep t i).1 ha]
        exact hh.trans (by change max (d t - δ) 0 ≤ d t - δ; rw [hmax])
      have hbound : ∀ k : ℕ, ∃ t, d t ≤ d 0 - (k : ℝ) * δ := by
        intro k
        induction k with
        | zero => exact ⟨0, by simp⟩
        | succ k ih =>
            obtain ⟨t, ht⟩ := ih
            obtain ⟨u, hu, ha⟩ := hfair i t
            refine ⟨u + 1, ?_⟩
            have hm := hmono hu
            have hd := hdrop u ha
            push_cast
            nlinarith
      obtain ⟨k, hk⟩ := exists_nat_gt (d 0 / δ)
      obtain ⟨t, ht⟩ := hbound k
      have hlarge : d 0 < (k : ℝ) * δ := (div_lt_iff₀ hδ).mp hk
      have := hnonneg t
      linarith
    obtain ⟨T, hT⟩ := hex
    refine ⟨T, ?_⟩
    intro t ht
    apply dist_eq_zero.mp
    exact le_antisymm ((hmono ht).trans (le_of_eq hT)) dist_nonneg
  choose T hT using hrobot
  refine ⟨Finset.univ.sup T, ?_⟩
  intro t ht i
  exact hT i t ((Finset.le_sup (Finset.mem_univ i)).trans ht)


end MobilityMatters.Plane
