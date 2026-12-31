module

public import MobilityMatters.Assemble.Search.Core

@[expose] public section

/-!
# Separating rays and forcing a visit to the junction

Use `crossing` when a unit-speed path in a star changes rays. The separator
`sep` is continuous and changes sign between distinct open rays. Its only
zero on the star is the junction. The intermediate value theorem therefore
supplies a visit time without any assumption on the search strategy.

The distance lemmas also apply to a single ray. Separation requires at least
two rays. These results serve linear search, moving-target search and evacuation.

| source | Lean name | status |
|---|---|---|
| (glue) distances on a ray and to the junction; the norm of a point of a ray | `rayPoint_zero`, `dist_rayPoint_same`, `dist_rayPoint_zero`, `norm_rayPoint` | PROVED |
| (glue) the angle between two distinct rays: cosine at most `κ = cos (2π/m)` | `kap`, `kap'`, `kap_lt_one`, `kap_lt_kap'`, `kap'_lt_one`, `cos_dich`, `cos_other` | PROVED |
| (glue) the separating function of a ray: positive on it, negative on the others, zero on the star only at the junction | `sep`, `sep_continuous`, `sep_rayPoint`, `sep_self`, `sep_zero`, `eq_zero_of_sep`, `sep_other_neg`, `sep_self_pos`, `rayPoint_ne`, `rayPoint_ne_zero` | PROVED |
| (glue) the crossing lemma: a unit-speed path of the star from one ray to another passes through the junction (used for [BaezaYates1993Searching] Thm 2.3 and [Brandt2020Rays] Obs. 2) | `continuousOn_of_lip`, `crossing` | PROVED |
-/

namespace MobilityMatters.Techniques.Search.Star

open MobilityMatters.Assemble.Search

noncomputable section

/-! ## Points of the star -/

/-- The point of ray `i` at depth `0` is the junction (the origin), for every number of rays `m`. -/
lemma rayPoint_zero (m i : ℕ) : rayPoint m i 0 = 0 := by
  apply PiLp.ext
  intro j
  fin_cases j <;> simp [rayPoint]

/-- Two points of the same ray `i` are at Euclidean distance `|a - b|`, the difference of their depths. -/
lemma dist_rayPoint_same (m i : ℕ) (a b : ℝ) :
    dist (rayPoint m i a) (rayPoint m i b) = |a - b| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [rayPoint, Real.dist_eq]
  set θ := 2 * Real.pi * (i : ℝ) / m
  have h : |a * Real.cos θ - b * Real.cos θ| ^ 2 +
      |a * Real.sin θ - b * Real.sin θ| ^ 2 = (a - b) ^ 2 := by
    rw [sq_abs, sq_abs]
    have := Real.sin_sq_add_cos_sq θ
    nlinarith [this]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [h, Real.sqrt_sq_eq_abs]

/-- A point of ray `i` at depth `a` is at distance `|a|` from the junction. -/
lemma dist_rayPoint_zero (m i : ℕ) (a : ℝ) : dist (rayPoint m i a) 0 = |a| := by
  rw [← rayPoint_zero m i, dist_rayPoint_same, sub_zero]

/-- The norm of the point of ray `i` at depth `a` is `|a|`. -/
lemma norm_rayPoint (m i : ℕ) (a : ℝ) : ‖rayPoint m i a‖ = |a| := by
  rw [← dist_zero_right, dist_rayPoint_zero]

/-! ## The separating function of a ray -/

/-- `κ = cos (2π/m)`. -/
def kap (m : ℕ) : ℝ := Real.cos (2 * Real.pi / m)

/-- A threshold strictly between `κ` and `1`. -/
def kap' (m : ℕ) : ℝ := (1 + kap m) / 2

/-- For at least two rays, `κ = cos (2π/m)` is strictly less than `1`. -/
lemma kap_lt_one {m : ℕ} (hm : 2 ≤ m) : kap m < 1 := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hpos : 0 < 2 * Real.pi / m := by positivity
  have hlt : 2 * Real.pi / m < 2 * Real.pi := by
    rw [div_lt_iff₀ (by linarith)]; nlinarith [Real.pi_pos]
  have hne : Real.cos (2 * Real.pi / m) ≠ 1 := by
    intro h
    rw [Real.cos_eq_one_iff_of_lt_of_lt (by linarith) hlt] at h
    linarith
  exact lt_of_le_of_ne (Real.cos_le_one _) hne

/-- For at least two rays, `κ` is strictly less than the threshold `κ'`. -/
lemma kap_lt_kap' {m : ℕ} (hm : 2 ≤ m) : kap m < kap' m := by
  have := kap_lt_one hm; unfold kap'; linarith

/-- For at least two rays, the threshold `κ'` is strictly less than `1`. -/
lemma kap'_lt_one {m : ℕ} (hm : 2 ≤ m) : kap' m < 1 := by
  have := kap_lt_one hm; unfold kap'; linarith

/-- The cosine of a multiple `2πk/m` is `1` or at most `κ`. -/
lemma cos_dich {m : ℕ} (hm : 2 ≤ m) (k : ℤ) :
    Real.cos (2 * Real.pi * k / m) = 1 ∨ Real.cos (2 * Real.pi * k / m) ≤ kap m := by
  have hmz : (0 : ℤ) < m := by exact_mod_cast (show 0 < m by omega)
  have hm0 : (m : ℝ) ≠ 0 := by
    have : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    linarith
  obtain ⟨r, q, hr0, hr1, hk⟩ : ∃ r q : ℤ, 0 ≤ r ∧ r < m ∧ k = r + m * q :=
    ⟨k % m, k / m, Int.emod_nonneg _ hmz.ne', Int.emod_lt_of_pos _ hmz,
      (Int.emod_add_mul_ediv k m).symm⟩
  have hcos : Real.cos (2 * Real.pi * k / m) = Real.cos (2 * Real.pi * r / m) := by
    have : 2 * Real.pi * (k : ℝ) / m = 2 * Real.pi * r / m + (q : ℝ) * (2 * Real.pi) := by
      rw [hk]; push_cast; field_simp
    rw [this, Real.cos_add_int_mul_two_pi]
  rw [hcos]
  rcases eq_or_lt_of_le hr0 with h0 | hpos
  · left; rw [← h0]; simp
  · right
    have hr1' : (1 : ℝ) ≤ r := by exact_mod_cast hpos
    have hrm : (r : ℝ) < m := by exact_mod_cast hr1
    have hmpos : (0 : ℝ) < m := by
      have : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
      exact this
    unfold kap
    by_cases h2 : 2 * r ≤ m
    · have h2' : 2 * (r : ℝ) ≤ m := by exact_mod_cast h2
      apply Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
      · rw [div_le_iff₀ hmpos]; nlinarith [Real.pi_pos]
      · apply div_le_div_of_nonneg_right _ hmpos.le
        nlinarith [Real.pi_pos]
    · push Not at h2
      have h2' : (m : ℝ) < 2 * r := by exact_mod_cast h2
      have hsym : Real.cos (2 * Real.pi * r / m) = Real.cos (2 * Real.pi * ((m : ℝ) - r) / m) := by
        rw [← Real.cos_two_pi_sub]; congr 1; field_simp
      rw [hsym]
      apply Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
      · rw [div_le_iff₀ hmpos]; nlinarith [Real.pi_pos]
      · apply div_le_div_of_nonneg_right _ hmpos.le
        have : (1 : ℝ) ≤ (m : ℝ) - r := by
          have : r + 1 ≤ (m : ℤ) := hr1
          have : (r : ℝ) + 1 ≤ m := by exact_mod_cast this
          linarith
        nlinarith [Real.pi_pos]

/-- Two distinct rays make an angle whose cosine is at most `κ`. -/
lemma cos_other {m : ℕ} (hm : 2 ≤ m) {i r : ℕ} (hi : i < m) (hr : r < m) (hne : i ≠ r) :
    Real.cos (2 * Real.pi * ((i : ℤ) - r : ℤ) / m) ≤ kap m := by
  rcases cos_dich hm ((i : ℤ) - r) with h | h
  · exfalso
    have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have hlt : |((i : ℤ) - r : ℤ)| < (m : ℤ) := by
      rw [abs_lt]; constructor <;> omega
    have hlt' : |(((i : ℤ) - r : ℤ) : ℝ)| < (m : ℝ) := by exact_mod_cast hlt
    rw [abs_lt] at hlt'
    rw [Real.cos_eq_one_iff_of_lt_of_lt] at h
    · have : (((i : ℤ) - r : ℤ) : ℝ) = 0 := by
        have hpi := Real.pi_pos
        rcases div_eq_zero_iff.1 h with h | h
        · rcases mul_eq_zero.1 h with h | h
          · exfalso; linarith
          · exact h
        · exfalso; linarith
      have : ((i : ℤ) - r : ℤ) = 0 := by exact_mod_cast this
      omega
    · rw [lt_div_iff₀ hmpos]; nlinarith [Real.pi_pos]
    · rw [div_lt_iff₀ hmpos]; nlinarith [Real.pi_pos]
  · exact h

/-- The **separating function** of ray `r`: the component along ray `r` minus `κ'` times the
norm.  It is positive on ray `r` and negative on the other rays (away from the junction). -/
def sep (m r : ℕ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  p 0 * Real.cos (2 * Real.pi * r / m) + p 1 * Real.sin (2 * Real.pi * r / m) - kap' m * ‖p‖

/-- The separating function `sep m r` is continuous on the plane. -/
lemma sep_continuous (m r : ℕ) : Continuous (sep m r) := by
  unfold sep; fun_prop

/-- For a nonnegative depth `a`, the separating function of ray `r` at the point of ray `i` at depth `a` equals `a * (cos (2π(i - r)/m) - κ')`. -/
lemma sep_rayPoint (m r i : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    sep m r (rayPoint m i a) =
      a * (Real.cos (2 * Real.pi * ((i : ℤ) - r : ℤ) / m) - kap' m) := by
  unfold sep
  rw [norm_rayPoint, abs_of_nonneg ha]
  have hang : 2 * Real.pi * ((((i : ℤ) - r : ℤ)) : ℝ) / m =
      2 * Real.pi * (i : ℝ) / m - 2 * Real.pi * (r : ℝ) / m := by
    push_cast; ring
  rw [hang, Real.cos_sub]
  simp only [rayPoint]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- On its own ray `r`, at a nonnegative depth `a`, the separating function equals `a * (1 - κ')`. -/
lemma sep_self (m r : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    sep m r (rayPoint m r a) = a * (1 - kap' m) := by
  rw [sep_rayPoint m r r ha]; simp

/-- The separating function vanishes at the junction. -/
lemma sep_zero (m r : ℕ) : sep m r 0 = 0 := by
  unfold sep; simp

/-- On the star, the separating function vanishes only at the junction. -/
lemma eq_zero_of_sep {m r : ℕ} (hm : 2 ≤ m) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ starPlane m) (h : sep m r p = 0) : p = 0 := by
  obtain ⟨i, a, rfl, ha⟩ := hp
  rw [sep_rayPoint m r i ha] at h
  rcases mul_eq_zero.1 h with h0 | h1
  · rw [h0, rayPoint_zero]
  · exfalso
    have hk := kap_lt_kap' hm
    have hk1 := kap'_lt_one hm
    rcases cos_dich hm ((i : ℤ) - r) with hc | hc <;> linarith

/-- On another ray, at a positive depth, the separating function is negative. -/
lemma sep_other_neg {m : ℕ} (hm : 2 ≤ m) {i r : ℕ} (hi : i < m) (hr : r < m) (hne : i ≠ r)
    {a : ℝ} (ha : 0 < a) : sep m r (rayPoint m i a) < 0 := by
  rw [sep_rayPoint m r i ha.le]
  have := cos_other hm hi hr hne
  have hk := kap_lt_kap' hm
  apply mul_neg_of_pos_of_neg ha
  linarith

/-- For at least two rays, the separating function of ray `r` is positive at every point of ray `r` at a positive depth. -/
lemma sep_self_pos {m : ℕ} (hm : 2 ≤ m) (r : ℕ) {a : ℝ} (ha : 0 < a) :
    0 < sep m r (rayPoint m r a) := by
  rw [sep_self m r ha.le]
  have := kap'_lt_one hm
  apply mul_pos ha; linarith

/-- Points of two different rays, at positive depths, are different. -/
lemma rayPoint_ne {m : ℕ} (hm : 2 ≤ m) {i r : ℕ} (hi : i < m) (hr : r < m) (hne : i ≠ r)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : rayPoint m i a ≠ rayPoint m r b := by
  intro h
  have h1 := sep_other_neg hm hi hr hne ha
  have h2 := sep_self_pos hm r hb
  rw [h] at h1
  linarith

/-- A point of a ray at a positive depth is not the junction. -/
lemma rayPoint_ne_zero (m i : ℕ) {a : ℝ} (ha : 0 < a) : rayPoint m i a ≠ 0 := by
  intro h
  have := norm_rayPoint m i a
  rw [h, norm_zero, abs_of_pos ha] at this
  linarith

/-! ## Continuity and the crossing lemma -/

/-- A path `g` that is `1`-Lipschitz forward in time (`dist (g s) (g t) ≤ t - s` for `0 ≤ s ≤ t`) is continuous on `[0, ∞)`. -/
lemma continuousOn_of_lip {g : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hlip : ∀ s t, 0 ≤ s → s ≤ t → dist (g s) (g t) ≤ t - s) :
    ContinuousOn g (Set.Ici 0) := by
  have hl : LipschitzOnWith 1 g (Set.Ici 0) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    intro x hx y hy
    simp only [NNReal.coe_one, one_mul, Real.dist_eq]
    rcases le_total x y with h | h
    · rw [abs_of_nonpos (sub_nonpos.2 h)]
      have := hlip x y hx h; linarith
    · rw [abs_of_nonneg (sub_nonneg.2 h), dist_comm]
      exact hlip y x hy h
  exact hl.continuousOn

/-- **The crossing lemma**: a path of the star that stands on ray `r` at the time `s` and on
another ray `r'` at the time `s'` passes through the junction in between. -/
lemma crossing {m : ℕ} (hm : 2 ≤ m) {g : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hlip : ∀ s t, 0 ≤ s → s ≤ t → dist (g s) (g t) ≤ t - s)
    (hstar : ∀ t, 0 ≤ t → g t ∈ starPlane m) {s s' : ℝ} (hs0 : 0 ≤ s) (hss : s ≤ s')
    {r r' : ℕ} (hr : r < m) (hr' : r' < m) (hne : r ≠ r') {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hgs : g s = rayPoint m r a) (hgs' : g s' = rayPoint m r' b) :
    ∃ u, s < u ∧ u < s' ∧ g u = 0 := by
  have hc : ContinuousOn (fun u => sep m r (g u)) (Set.Icc s s') :=
    (sep_continuous m r).comp_continuousOn
      ((continuousOn_of_lip hlip).mono (fun u hu => le_trans hs0 hu.1))
  have h1 : 0 < sep m r (g s) := by rw [hgs]; exact sep_self_pos hm r ha
  have h2 : sep m r (g s') < 0 := by rw [hgs']; exact sep_other_neg hm hr' hr hne.symm hb
  obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc' hss hc ⟨h2.le, h1.le⟩
  have hgu : g u = 0 := eq_zero_of_sep hm (hstar u (le_trans hs0 hu.1)) hu0
  refine ⟨u, lt_of_le_of_ne hu.1 ?_, lt_of_le_of_ne hu.2 ?_, hgu⟩
  · intro h; rw [h, hgu, sep_zero] at h1; exact lt_irrefl _ h1
  · intro h; rw [← h, hgu, sep_zero] at h2; exact lt_irrefl _ h2

end

end MobilityMatters.Techniques.Search.Star
