module

public import MobilityMatters.Survey.EvacuationDisk

@[expose] public section

/-!
# The arc hull of a set of circle points with pairwise chords below `√3`

Piece of the strict sender/receiver lower bound of [Georgiou2022Asymmetric] Theorem 12
(pp. 12-15; hub task 1481).  It is the arc part of Lemma 13 (p. 13): the points of the unit
circle that are unexplored at time `1 + 2π/3` have pairwise chords below `√3`, so they lie in
an arc of angular length at most `2π/3`, whose two ends they accumulate at.

| Source | Lean name | Status |
|---|---|---|
| [Georgiou2022Asymmetric] Lemma 13, p. 13 (arc containing the unexplored points) | `arc_hull` | PROVED |

Proof: fix a point `a₀ = circlePoint α` of the set; every other point has a lift within `2π/3`
of `α` (a chord below `√3` means a cosine above `-1/2`); the lifts form a bounded set `L` whose
`sInf` and `sSup` are the ends of the arc; two lifts differ by less than `4π/3` and have a chord
below `√3`, so they differ by less than `2π/3`; `circlePoint` is `1`-Lipschitz
(`dist_circlePoint_le`), which gives the accumulation at both ends.
-/

namespace MobilityMatters.Survey.EvacuationRows.DiskSrStrict

open MobilityMatters.Survey.EvacuationDisk

/-- A real number of absolute value below `4π/3` whose cosine exceeds `-1/2` has absolute
value below `2π/3`. -/
theorem abs_lt_of_cos_gt_neg_half {x : ℝ} (h1 : |x| < 4 * Real.pi / 3)
    (h2 : -(1 / 2 : ℝ) < Real.cos x) : |x| < 2 * Real.pi / 3 := by
  by_contra hge
  replace hge := not_lt.mp hge
  have hpi := Real.pi_pos
  have hyabs : |(|x| - Real.pi)| ≤ Real.pi / 3 := by
    rw [abs_le]; constructor <;> linarith
  have hcy : Real.cos (Real.pi / 3) ≤ Real.cos |(|x| - Real.pi)| :=
    Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) hyabs
  rw [Real.cos_abs, Real.cos_pi_div_three] at hcy
  have hcx : Real.cos x = - Real.cos (|x| - Real.pi) := by
    rw [← Real.cos_abs x, ← Real.cos_add_pi (|x| - Real.pi)]
    congr 1; ring
  linarith

/-- A chord below `√3` between two circle points means the cosine of their angle difference
exceeds `-1/2`. -/
theorem cos_gt_neg_half_of_dist_lt {a b : ℝ}
    (h : dist (circlePoint a) (circlePoint b) < Real.sqrt 3) :
    -(1 / 2 : ℝ) < Real.cos (a - b) := by
  have hsq := dist_circlePoint_sq a b
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hd := dist_nonneg (x := circlePoint a) (y := circlePoint b)
  have hs := Real.sqrt_nonneg 3
  have : dist (circlePoint a) (circlePoint b) ^ 2 < 3 := by nlinarith
  linarith

/-- `circlePoint` is `2π`-periodic. -/
theorem circlePoint_sub_int_mul (θ : ℝ) (n : ℤ) :
    circlePoint (θ - n * (2 * Real.pi)) = circlePoint θ := by
  simp only [circlePoint, Real.cos_sub_int_mul_two_pi, Real.sin_sub_int_mul_two_pi]

/-- Every point of the unit circle is `circlePoint θ` for some `θ` within `π` of a given `α`. -/
theorem exists_lift_near (p : EuclideanSpace ℝ (Fin 2))
    (hp : p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (α : ℝ) :
    ∃ θ : ℝ, |θ - α| ≤ Real.pi ∧ circlePoint θ = p := by
  obtain ⟨θ, -, -, hθ⟩ := exists_angle ⟨p, hp⟩
  have hθ' : circlePoint θ = p := hθ
  have hpi := Real.pi_pos
  have hr := abs_sub_round ((θ - α) / (2 * Real.pi))
  refine ⟨θ - (round ((θ - α) / (2 * Real.pi)) : ℤ) * (2 * Real.pi), ?_, ?_⟩
  · have hk : 2 * Real.pi * ((θ - α) / (2 * Real.pi)) = θ - α := by field_simp
    have heq : θ - (round ((θ - α) / (2 * Real.pi)) : ℤ) * (2 * Real.pi) - α
        = 2 * Real.pi * ((θ - α) / (2 * Real.pi) - (round ((θ - α) / (2 * Real.pi)) : ℤ)) := by
      rw [mul_sub, hk]; ring
    rw [heq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    calc 2 * Real.pi * |(θ - α) / (2 * Real.pi) - (round ((θ - α) / (2 * Real.pi)) : ℤ)|
        ≤ 2 * Real.pi * (1 / 2) := mul_le_mul_of_nonneg_left hr (by positivity)
      _ = Real.pi := by ring
  · rw [circlePoint_sub_int_mul]; exact hθ'

/-- The lifts of the points of `U` that lie within `2π/3` of `α`. -/
def liftSet (U : Set (EuclideanSpace ℝ (Fin 2))) (α : ℝ) : Set ℝ :=
  {θ | α - 2 * Real.pi / 3 < θ ∧ θ < α + 2 * Real.pi / 3 ∧ circlePoint θ ∈ U}

theorem mem_liftSet {U : Set (EuclideanSpace ℝ (Fin 2))} {α θ : ℝ} :
    θ ∈ liftSet U α ↔
      α - 2 * Real.pi / 3 < θ ∧ θ < α + 2 * Real.pi / 3 ∧ circlePoint θ ∈ U :=
  Iff.rfl

/-- A nonempty set of points of the unit circle whose pairwise chords are all shorter than
`√3` lies in an arc `circlePoint '' [lo, hi]` of angular length `hi - lo ≤ 2π/3`, and has
points arbitrarily close to both ends of that arc. -/
theorem arc_hull (U : Set (EuclideanSpace ℝ (Fin 2)))
    (hU : U ⊆ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (hne : U.Nonempty)
    (hpair : ∀ p ∈ U, ∀ q ∈ U, dist p q < Real.sqrt 3) :
    ∃ lo hi : ℝ, lo ≤ hi ∧ hi - lo ≤ 2 * Real.pi / 3 ∧
      (∀ p ∈ U, ∃ θ : ℝ, lo ≤ θ ∧ θ ≤ hi ∧ p = circlePoint θ) ∧
      (∀ ε : ℝ, 0 < ε → ∃ p ∈ U, dist p (circlePoint lo) < ε) ∧
      (∀ ε : ℝ, 0 < ε → ∃ p ∈ U, dist p (circlePoint hi) < ε) := by
  obtain ⟨a₀, ha₀⟩ := hne
  obtain ⟨α, -, -, hα⟩ := exists_angle ⟨a₀, hU ha₀⟩
  have hα' : circlePoint α = a₀ := hα
  have hpi := Real.pi_pos
  have hlift : ∀ p ∈ U, ∃ θ ∈ liftSet U α, circlePoint θ = p := by
    intro p hp
    obtain ⟨θ, hθα, hθp⟩ := exists_lift_near p (hU hp) α
    have hc : -(1 / 2 : ℝ) < Real.cos (θ - α) :=
      cos_gt_neg_half_of_dist_lt (by rw [hθp, hα']; exact hpair p hp a₀ ha₀)
    have h := abs_lt_of_cos_gt_neg_half (by linarith) hc
    rw [abs_lt] at h
    refine ⟨θ, mem_liftSet.mpr ⟨by linarith, by linarith, ?_⟩, hθp⟩
    rw [hθp]; exact hp
  obtain ⟨θ₀, hθ₀, -⟩ := hlift a₀ ha₀
  have hLne : (liftSet U α).Nonempty := ⟨θ₀, hθ₀⟩
  have hab : BddAbove (liftSet U α) :=
    ⟨α + 2 * Real.pi / 3, fun θ h => (mem_liftSet.mp h).2.1.le⟩
  have hbb : BddBelow (liftSet U α) :=
    ⟨α - 2 * Real.pi / 3, fun θ h => (mem_liftSet.mp h).1.le⟩
  have hdiff : ∀ θ₁ ∈ liftSet U α, ∀ θ₂ ∈ liftSet U α, θ₁ - θ₂ < 2 * Real.pi / 3 := by
    intro θ₁ h₁ θ₂ h₂
    obtain ⟨h₁a, h₁b, h₁U⟩ := mem_liftSet.mp h₁
    obtain ⟨h₂a, h₂b, h₂U⟩ := mem_liftSet.mp h₂
    have hc := cos_gt_neg_half_of_dist_lt (hpair _ h₁U _ h₂U)
    have h := abs_lt_of_cos_gt_neg_half
      (by rw [abs_lt]; constructor <;> linarith) hc
    exact (abs_lt.mp h).2
  refine ⟨sInf (liftSet U α), sSup (liftSet U α), (csInf_le hbb hθ₀).trans (le_csSup hab hθ₀), ?_, ?_, ?_, ?_⟩
  · have hle : ∀ θ₂ ∈ liftSet U α, sSup (liftSet U α) - 2 * Real.pi / 3 ≤ θ₂ := by
      intro θ₂ h₂
      have : sSup (liftSet U α) ≤ θ₂ + 2 * Real.pi / 3 :=
        csSup_le hLne (fun θ₁ h₁ => by linarith [hdiff θ₁ h₁ θ₂ h₂])
      linarith
    have := le_csInf hLne hle
    linarith
  · intro p hp
    obtain ⟨θ, hθL, hθp⟩ := hlift p hp
    exact ⟨θ, csInf_le hbb hθL, le_csSup hab hθL, hθp.symm⟩
  · intro ε hε
    obtain ⟨θ, hθL, hθlt⟩ :=
      exists_lt_of_csInf_lt hLne (show sInf (liftSet U α) < sInf (liftSet U α) + ε by linarith)
    refine ⟨circlePoint θ, (mem_liftSet.mp hθL).2.2,
      lt_of_le_of_lt (dist_circlePoint_le _ _) ?_⟩
    have := csInf_le hbb hθL
    rw [abs_lt]; constructor <;> linarith
  · intro ε hε
    obtain ⟨θ, hθL, hθgt⟩ :=
      exists_lt_of_lt_csSup hLne (show sSup (liftSet U α) - ε < sSup (liftSet U α) by linarith)
    refine ⟨circlePoint θ, (mem_liftSet.mp hθL).2.2,
      lt_of_le_of_lt (dist_circlePoint_le _ _) ?_⟩
    have := le_csSup hab hθL
    rw [abs_lt]; constructor <;> linarith

end MobilityMatters.Survey.EvacuationRows.DiskSrStrict
