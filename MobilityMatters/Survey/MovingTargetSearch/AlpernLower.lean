module

public import MobilityMatters.Survey.MovingTargetSearch.Strategies

@[expose] public section

/-!
# Moving-target search: the lower bound `(3+u)²/(1-u)²` for one robot, target moving away

[Alpern2003Theory] (as reported by [Coleman2022Line, Theorem 6]): one robot that knows the
speed `u` of a target moving away from the origin (and does not know its distance) cannot
capture every target within a ratio below `(3+u)²/(1-u)²`.  Together with the zigzag of
`Strategies.lean` (`away_speed_zigzag_upper`) this is the optimality of the variant.

The proof, in three parts:

1. **The common trajectory.**  Take a reference target with the same speed so far away that
   the robot cannot meet it for a long time.  By `first_meeting`, any other target that is
   captured early is met by the robot of the reference run: so if every target had a ratio
   below `ρ`, the reference trajectory `x` would meet every target `(σ, d)` (side `σ = ±1`,
   distance `1 ≤ d ≤ Dmax`) at a time `τ` with `(1-u) τ < ρ d` (`σ x(τ) - u τ = d`).
2. **The alternating levels.**  Let `φ_σ(t) = σ x(t) - u t`.  From a time `T_0` where
   `φ_+ = A`, let `T_{k+1}` maximise `φ_{-σ_k}` on `[0, T_k]` and `a_{k+1}` be that maximum.
   The robot crossed from one side to the other: `(1-u) T_k ≥ a_k + a_{k+1} + (1+u) T_{k+1}`.
   A target just beyond `a_{k+1}` on the side of `a_{k+1}` is met only after `T_k`, which
   gives `a_k + a_{k+1} + (1+u) T_k ≤ ρ a_{k+1}`.
3. **Gal's lemma, with weights.**  With `c = (1+u)/(1-u)` the ratios
   `m_k = ((1+u) T_k + a_k)/a_k` increase by `η > 0` at each step back in time and stay below
   `(ρ-1)/c`, because the quadratic `c m² - (ρ-1) m + (c+1)(ρ-1)` has no real root exactly when
   `ρ < 1 + 4c(c+1) = (3+u)²/(1-u)²`; with `A` large there are too many steps.
-/

namespace MobilityMatters.Survey.MovingTargetSearch.Proofs

open MobilityMatters.Formalization
open MobilityMatters.Search
open MobilityMatters.Assemble.MovingTarget
open MobilityMatters.Assemble.Search (Communication Learns rayPoint starPlane dist_line)
open MobilityMatters.Survey.MovingTargetSearch.Models

/-! ## Gal's lemma, with weights -/

section gal

variable {c ρ : ℝ} (hc : 0 < c) (hρ : 1 < ρ) (hρf : ρ - 1 < 4 * c * (c + 1))
include hc hρ hρf

/-- The gain of one step. -/
noncomputable def galEta (c ρ : ℝ) : ℝ := (4 * c * (c + 1) - (ρ - 1)) / (4 * c)

omit hρ in
lemma galEta_pos : 0 < galEta c ρ := by
  unfold galEta; apply div_pos <;> linarith

omit hρ in
/-- **One step**: `m ≥ m' + η` and `c m' < ρ - 1`. -/
lemma gal_step {a0 a1 m m' : ℝ} (ha0 : 0 < a0) (ha1 : 0 < a1) (hm' : 1 ≤ m')
    (hI1 : (c + 1) * a0 + c * (m' * a1) ≤ m * a0) (hI2 : m * a0 ≤ (ρ - 1) * a1) :
    m' + galEta c ρ ≤ m ∧ c * m' < ρ - 1 := by
  have hη := galEta_pos hc hρf
  have hcm : c * m' * a1 < (ρ - 1) * a1 := by nlinarith
  have hP : 0 < ρ - 1 - c * m' := by
    have := lt_of_mul_lt_mul_right hcm ha1.le; linarith
  refine ⟨?_, by linarith⟩
  have hquad : (m' + galEta c ρ) * (ρ - 1 - c * m') ≤ (c + 1) * (ρ - 1) := by
    have h1 : galEta c ρ * (ρ - 1) = (c + 1) * (ρ - 1) - (ρ - 1) ^ 2 / (4 * c) := by
      unfold galEta; field_simp
    have h2 : m' * (ρ - 1) - c * m' ^ 2 ≤ (ρ - 1) ^ 2 / (4 * c) := by
      rw [le_div_iff₀ (by linarith)]; nlinarith [sq_nonneg (2 * c * m' - (ρ - 1))]
    have h3 : 0 ≤ galEta c ρ * (c * m') := by positivity
    nlinarith
  by_contra hlt
  push Not at hlt
  have hA : c * m' * a1 ≤ (m - c - 1) * a0 := by nlinarith
  have hB : (c + 1) * a0 ≤ (ρ - 1 - c * m') * a1 := by nlinarith
  have hpos : 0 < m - c - 1 := by
    by_contra h
    push Not at h
    have : (m - c - 1) * a0 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h ha0.le
    have : 0 < c * m' * a1 := by positivity
    linarith
  have hC : c * m' * (c + 1) * a1 ≤ (m - c - 1) * (ρ - 1 - c * m') * a1 := by
    calc c * m' * (c + 1) * a1 = (c * m' * a1) * (c + 1) := by ring
      _ ≤ ((m - c - 1) * a0) * (c + 1) := mul_le_mul_of_nonneg_right hA (by linarith)
      _ = (m - c - 1) * ((c + 1) * a0) := by ring
      _ ≤ (m - c - 1) * ((ρ - 1 - c * m') * a1) := mul_le_mul_of_nonneg_left hB hpos.le
      _ = (m - c - 1) * (ρ - 1 - c * m') * a1 := by ring
  have hD : c * m' * (c + 1) ≤ (m - c - 1) * (ρ - 1 - c * m') := le_of_mul_le_mul_right hC ha1
  have hE : (m - c - 1) * (ρ - 1 - c * m') < (m' + galEta c ρ - c - 1) * (ρ - 1 - c * m') :=
    mul_lt_mul_of_pos_right (by linarith) hP
  nlinarith

omit hρ in
/-- **Gal's lemma**: no sequences satisfy the two inequalities for `N` steps once
`(N - 1) η ≥ (ρ - 1)/c`. -/
lemma gal_contra (a M : ℕ → ℝ) (N : ℕ) (hN : 1 ≤ N)
    (hNη : (ρ - 1) / c ≤ ((N : ℝ) - 1) * galEta c ρ)
    (ha : ∀ k ≤ N, 0 < a k) (hM : ∀ k ≤ N, a k ≤ M k)
    (hI1 : ∀ k < N, (c + 1) * a k + c * M (k + 1) ≤ M k)
    (hI2 : ∀ k < N, M k ≤ (ρ - 1) * a (k + 1)) : False := by
  have hr : ∀ k ≤ N, M k = M k / a k * a k := fun k hk => by
    have := ha k hk; field_simp
  have hr1 : ∀ k ≤ N, 1 ≤ M k / a k := fun k hk => by
    rw [le_div_iff₀ (ha k hk)]; linarith [hM k hk]
  have hstep : ∀ k < N, M (k + 1) / a (k + 1) + galEta c ρ ≤ M k / a k ∧
      c * (M (k + 1) / a (k + 1)) < ρ - 1 := by
    intro k hk
    apply gal_step hc hρf (ha k hk.le) (ha (k + 1) hk) (hr1 (k + 1) hk)
    · rw [← hr (k + 1) hk, ← hr k hk.le]; exact hI1 k hk
    · rw [← hr k hk.le]; exact hI2 k hk
  have hclaim : ∀ j ≤ N, 1 + (j : ℝ) * galEta c ρ ≤ M (N - j) / a (N - j) := by
    intro j
    induction j with
    | zero => intro _; simp only [Nat.cast_zero, zero_mul, add_zero, Nat.sub_zero]
              exact hr1 N le_rfl
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have e : N - j = N - (j + 1) + 1 := by omega
      have h2 := (hstep (N - (j + 1)) (by omega)).1
      rw [← e] at h2
      push_cast
      linarith
  have h1 := hclaim (N - 1) (by omega)
  rw [show N - (N - 1) = 0 + 1 by omega] at h1
  have h2 := (hstep 0 (by omega)).2
  have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub hN]; simp
  rw [hcast] at h1
  have h3 : ρ - 1 ≤ c * (((N : ℝ) - 1) * galEta c ρ) := by
    rw [div_le_iff₀ hc] at hNη; linarith
  nlinarith

end gal

/-! ## The alternating levels -/

/-- `c = (1+u)/(1-u)`. -/
noncomputable def alpC (u : ℝ) : ℝ := (1 + u) / (1 - u)

/-- The number of steps of Gal's lemma. -/
noncomputable def alpN (u ρ : ℝ) : ℕ := ⌈(ρ - 1) / alpC u / galEta (alpC u) ρ⌉₊ + 2

/-- The top level `A = (ρ-1)^(N+1)`. -/
noncomputable def alpA (u ρ : ℝ) : ℝ := (ρ - 1) ^ (alpN u ρ + 1)

/-- The largest distance the adversary uses. -/
noncomputable def alpDmax (u ρ : ℝ) : ℝ := ρ * alpA u ρ / (1 - u) + 1

lemma alpC_facts {u : ℝ} (hu : 0 ≤ u) (hu1 : u < 1) :
    0 < alpC u ∧ alpC u * (1 - u) = 1 + u ∧
      4 * alpC u * (alpC u + 1) = (3 + u) ^ 2 / (1 - u) ^ 2 - 1 := by
  have hv : 0 < 1 - u := by linarith
  refine ⟨by unfold alpC; positivity, by unfold alpC; field_simp, ?_⟩
  unfold alpC; field_simp; ring

/-- The argmax of `σ x - u t` on `[0, T]`. -/
noncomputable def amax (x : ℝ → ℝ) (u σ T : ℝ) : ℝ := by
  classical
  exact if h : ∃ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T, σ * x t - u * t ≤ σ * x s - u * s
    then Classical.choose h else 0

lemma amax_spec {x : ℝ → ℝ} {u σ T : ℝ} (hx : ContinuousOn x (Set.Ici 0)) (hT : 0 ≤ T) :
    amax x u σ T ∈ Set.Icc 0 T ∧
      ∀ t ∈ Set.Icc 0 T, σ * x t - u * t ≤ σ * x (amax x u σ T) - u * amax x u σ T := by
  classical
  have hcont : ContinuousOn (fun t => σ * x t - u * t) (Set.Icc 0 T) :=
    ((hx.mono Set.Icc_subset_Ici_self).const_smul σ).sub
      (continuous_const.mul continuous_id).continuousOn
  obtain ⟨s, hs, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 hT) hcont
  have h : ∃ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T, σ * x t - u * t ≤ σ * x s - u * s :=
    ⟨s, hs, fun t ht => hmax ht⟩
  unfold amax
  rw [dite_eq_left h]
  exact Classical.choose_spec h

/-- The times of the alternating levels. -/
noncomputable def chainT (x : ℝ → ℝ) (u T0 : ℝ) : ℕ → ℝ
  | 0 => T0
  | k + 1 => amax x u ((-1) ^ (k + 1)) (chainT x u T0 k)

lemma sgn_mul_le_abs {s y : ℝ} (hs : s = 1 ∨ s = -1) : s * y ≤ |y| := by
  rcases hs with h | h <;> rw [h]
  · simpa using le_abs_self y
  · simpa using neg_le_abs y

/-- **The pure lower bound**: a trajectory that meets every target `(σ, d)`, `1 ≤ d ≤ Dmax`,
within the ratio `ρ < (3+u)²/(1-u)²` does not exist. -/
theorem alpern_pure {u ρ : ℝ} (hu : 0 ≤ u) (hu1 : u < 1) (hρ2 : 2 ≤ ρ)
    (hρf : ρ < (3 + u) ^ 2 / (1 - u) ^ 2) (x : ℝ → ℝ) (hx0 : x 0 = 0)
    (hlip : ∀ s t, 0 ≤ s → s ≤ t → |x t - x s| ≤ t - s)
    (hP : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ d, 1 ≤ d → d ≤ alpDmax u ρ →
      ∃ τ, 0 ≤ τ ∧ (1 - u) * τ < ρ * d ∧ σ * x τ - u * τ = d) : False := by
  obtain ⟨hc, hcu, hc4⟩ := alpC_facts hu hu1
  set c := alpC u with hc_def
  have hv : 0 < 1 - u := by linarith
  have hρf' : ρ - 1 < 4 * c * (c + 1) := by rw [hc4]; linarith
  have hρ : 1 < ρ := by linarith
  have hη := galEta_pos hc hρf'
  set N := alpN u ρ with hN_def
  have hN : 1 ≤ N := by rw [hN_def, alpN]; omega
  have hNη : (ρ - 1) / c ≤ ((N : ℝ) - 1) * galEta c ρ := by
    set X := (ρ - 1) / c / galEta c ρ with hX
    have h1 := Nat.le_ceil X
    have h2 : ((N : ℝ) - 1) = (⌈X⌉₊ : ℝ) + 1 := by
      rw [hN_def, alpN]; push_cast; ring
    have h3 : (ρ - 1) / c = X * galEta c ρ := by rw [hX]; field_simp
    rw [h3, h2]
    exact mul_le_mul_of_nonneg_right (by linarith) hη.le
  set A := alpA u ρ with hA_def
  have hA : A = (ρ - 1) ^ (N + 1) := rfl
  have hA1 : 1 ≤ A := by rw [hA]; exact one_le_pow₀ (by linarith)
  set Dmax := alpDmax u ρ with hDmax_def
  have hAD : ρ * A / (1 - u) + 1 = Dmax := rfl
  have hρA : A ≤ ρ * A / (1 - u) := by
    rw [le_div_iff₀ hv]; nlinarith
  have hcont := continuousOn_of_lip x hlip
  have hxt : ∀ t, 0 ≤ t → |x t| ≤ t := fun t ht => by
    have := hlip 0 t le_rfl ht; rwa [hx0, sub_zero, sub_zero] at this
  obtain ⟨T0, hT00, hT0ρ, hT0A⟩ := hP 1 (Or.inl rfl) A hA1 (by linarith)
  have hT0lt : T0 < ρ * A / (1 - u) := by rw [lt_div_iff₀ hv]; linarith
  set T := chainT x u T0 with hT_def
  set sg : ℕ → ℝ := fun k => (-1) ^ k with hsg_def
  set a : ℕ → ℝ := fun k => sg k * x (T k) - u * T k with ha_def
  have hsg : ∀ k, sg k = 1 ∨ sg k = -1 := fun k => neg_one_pow_eq_or ℝ k
  have hsg1 : ∀ k, sg (k + 1) = -sg k := fun k => by simp [hsg_def, pow_succ]
  have hTs : ∀ k, T (k + 1) = amax x u (sg (k + 1)) (T k) := fun k => rfl
  have hTk : ∀ k, 0 ≤ T k ∧ T k ≤ T0 := by
    intro k
    induction k with
    | zero => exact ⟨hT00, le_rfl⟩
    | succ k ih =>
      have := (amax_spec (σ := sg (k + 1)) (u := u) hcont ih.1).1
      rw [hTs]
      exact ⟨this.1, this.2.trans ih.2⟩
  have hTle : ∀ k, T (k + 1) ≤ T k := fun k => by
    rw [hTs]; exact (amax_spec (σ := sg (k + 1)) (u := u) hcont (hTk k).1).1.2
  have hmax : ∀ k, ∀ t ∈ Set.Icc 0 (T k), sg (k + 1) * x t - u * t ≤ a (k + 1) := by
    intro k t ht
    have := (amax_spec (σ := sg (k + 1)) (u := u) hcont (hTk k).1).2 t ht
    show _ ≤ sg (k + 1) * x (T (k + 1)) - u * T (k + 1)
    rw [hTs]; exact this
  have ha0 : a 0 = A := by
    show (-1 : ℝ) ^ 0 * x T0 - u * T0 = A
    rw [pow_zero]; exact hT0A
  have hale : ∀ k, a (k + 1) ≤ T0 := by
    intro k
    have h1 := sgn_mul_le_abs (y := x (T (k + 1))) (hsg (k + 1))
    have h2 := hxt _ (hTk (k + 1)).1
    have h3 := (hTk (k + 1)).2
    have h4 : 0 ≤ u * T (k + 1) := mul_nonneg hu (hTk (k + 1)).1
    show sg (k + 1) * x (T (k + 1)) - u * T (k + 1) ≤ T0
    linarith
  -- the robot crossed from one side to the other
  have htravel : ∀ k, a k + a (k + 1) + (1 + u) * T (k + 1) ≤ (1 - u) * T k := by
    intro k
    have hl := hlip (T (k + 1)) (T k) (hTk _).1 (hTle k)
    have hs := sgn_mul_le_abs (y := x (T k) - x (T (k + 1))) (hsg k)
    have e1 : sg k * x (T k) = a k + u * T k := by simp only [ha_def]; ring
    have e2 : sg k * x (T (k + 1)) = -(a (k + 1) + u * T (k + 1)) := by
      simp only [ha_def]; rw [hsg1]; ring
    rw [mul_sub, e1, e2] at hs
    linarith
  -- the target just beyond `a (k+1)`
  have hadv : ∀ k, ∀ d, 1 ≤ d → d ≤ Dmax → a (k + 1) < d →
      d + a k + (1 + u) * T k < ρ * d := by
    intro k d hd1 hdD hlt
    obtain ⟨τ, hτ0, hτρ, hτd⟩ := hP (sg (k + 1)) (hsg (k + 1)) d hd1 hdD
    have hτT : T k < τ := by
      by_contra h
      push Not at h
      have := hmax k τ ⟨hτ0, h⟩
      linarith
    have hl := hlip (T k) τ (hTk k).1 hτT.le
    have hs := sgn_mul_le_abs (y := x τ - x (T k)) (hsg (k + 1))
    have e1 : sg (k + 1) * x (T k) = -(a k + u * T k) := by
      simp only [ha_def]; rw [hsg1]; ring
    rw [mul_sub, e1] at hs
    linarith
  have hI2 : ∀ k, 1 ≤ a (k + 1) → a k + a (k + 1) + (1 + u) * T k ≤ ρ * a (k + 1) := by
    intro k h1
    apply le_of_forall_pos_lt_add
    intro ε hε
    have hρ0 : 0 < ρ := by linarith
    set δ := min 1 (ε / ρ) with hδ_def
    have hδ : 0 < δ := lt_min one_pos (div_pos hε hρ0)
    have hδ1 : δ ≤ 1 := min_le_left _ _
    have hδε : ρ * δ ≤ ε := by
      have := mul_le_mul_of_nonneg_left (min_le_right 1 (ε / ρ)) hρ0.le
      rwa [mul_div_cancel₀ _ hρ0.ne'] at this
    have := hadv k (a (k + 1) + δ) (by linarith) (by linarith [hale k]) (by linarith)
    nlinarith
  have hdrop : ∀ k, a (k + 1) < 1 → a k < ρ - 1 := fun k h => by
    have := hadv k 1 le_rfl (by linarith) h
    have : 0 ≤ (1 + u) * T k := mul_nonneg (by linarith) (hTk k).1
    linarith
  have hlev : ∀ k ≤ N, (ρ - 1) ^ (N + 1 - k) ≤ a k := by
    intro k
    induction k with
    | zero => intro _; rw [ha0, hA]; simp
    | succ k ih =>
      intro hk
      have hak := ih (by omega)
      have hpow1 : ρ - 1 ≤ (ρ - 1) ^ (N + 1 - k) := le_self_pow₀ (by linarith) (by omega)
      have h1 : 1 ≤ a (k + 1) := by
        by_contra h
        push Not at h
        have := hdrop k h
        linarith
      have h2 := hI2 k h1
      have h3 : a k ≤ (ρ - 1) * a (k + 1) := by
        have : 0 ≤ (1 + u) * T k := mul_nonneg (by linarith) (hTk k).1
        linarith
      have e : (ρ - 1) ^ (N + 1 - k) = (ρ - 1) * (ρ - 1) ^ (N + 1 - (k + 1)) := by
        rw [← pow_succ']; congr 1; omega
      rw [e] at hak
      exact le_of_mul_le_mul_left (hak.trans h3) (by linarith)
  have hapos : ∀ k ≤ N, 1 ≤ a k := fun k hk =>
    le_trans (one_le_pow₀ (by linarith)) (hlev k hk)
  apply gal_contra hc hρf' a (fun k => (1 + u) * T k + a k) N hN hNη
  · intro k hk; linarith [hapos k hk]
  · intro k hk
    have : 0 ≤ (1 + u) * T k := mul_nonneg (by linarith) (hTk k).1
    linarith
  · intro k _
    have hm := mul_le_mul_of_nonneg_left (htravel k) hc.le
    have e : c * ((1 - u) * T k) = (1 + u) * T k := by rw [← mul_assoc, hcu]
    linarith
  · intro k hk
    have := hI2 k (hapos (k + 1) hk)
    linarith

/-! ## The common trajectory, and the lower bound -/

lemma abs_coord_le_dist (p q : EuclideanSpace ℝ (Fin 2)) : |p 0 - q 0| ≤ dist p q := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq]
  apply Real.abs_le_sqrt
  rw [sq_abs, sq_abs]
  nlinarith [sq_nonneg (p 1 - q 1)]

/-- **The lower bound `(3+u)²/(1-u)²`** [Alpern2003Theory]: one robot, target moving away, the
robots do not know the distance (they may know the speed); for every speed. -/
theorem away_lower_alpern (axes : MTAxes) (goal : MTGoal) (hrob : axes.robots = .one)
    (hdom : axes.domain = .line) (hdir : axes.direction = .away)
    (hkd : knowsDistance axes.knowledge = false) :
    RNeedsAt (assemble axes goal) (fun w => (assemble axes goal).realParam .targetSpeed w)
      (fun _ => True)
      (fun w => ((((3 : ℝ) + ((assemble axes goal).realParam .targetSpeed w)) ^ 2) /
        (((1 : ℝ) - ((assemble axes goal).realParam .targetSpeed w)) ^ 2))) := by
  intro algS hsolve w0 _ _ ε hε
  by_contra hcon
  push Not at hcon
  obtain ⟨hk, hstart, hspeed, -, -⟩ := algS.2
  have hk1 : algS.1.k = 1 := by have := hk; rw [hrob] at this; exact this
  have ht0 := away_of_wf hdir w0.2
  have hu : 0 ≤ w0.1.u := w0.2.2.2.2.2.1
  have hu1 : w0.1.u < 1 := w0.2.2.2.2.2.2 ht0
  set u := w0.1.u with hu_def
  have hv : 0 < 1 - u := by linarith
  have hf9 : 9 ≤ (3 + u) ^ 2 / (1 - u) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  set ρ := max ((3 + u) ^ 2 / (1 - u) ^ 2 - ε) 2 with hρ_def
  have hρ2 : 2 ≤ ρ := le_max_right _ _
  have hρf : ρ < (3 + u) ^ 2 / (1 - u) ^ 2 := max_lt (by linarith) (by linarith)
  have hA1 : 1 ≤ alpA u ρ := one_le_pow₀ (by linarith)
  have hDmax1 : 1 ≤ alpDmax u ρ := by
    have : 0 ≤ ρ * alpA u ρ / (1 - u) := by
      apply div_nonneg (mul_nonneg (by linarith) (by linarith)) hv.le
    unfold alpDmax; linarith
  set Dmax := alpDmax u ρ with hDmax_def
  set Dref := ρ * Dmax / (1 - u) + 1 with hDref_def
  have hDref : ρ * Dmax / (1 - u) < Dref := by linarith
  have hDref1 : 1 ≤ Dref := by
    have : 0 ≤ ρ * Dmax / (1 - u) := div_nonneg (mul_nonneg (by linarith) (by linarith)) hv.le
    linarith
  let inst : ℕ → ℝ → MTInstance := fun r d => ⟨algS.1.k, 2, r, false, d, u⟩
  have hwf : ∀ r d, r < 2 → 1 ≤ d → WellFormed axes (inst r d) := by
    intro r d hr hd
    refine ⟨hk, ?_, ?_, hd, hu, fun _ => hu1⟩
    · rw [hdom]; exact ⟨rfl, hr⟩
    · rw [hdir]; rfl
  have hwr := hwf 0 Dref (by norm_num) hDref1
  obtain ⟨t1, ht10, -, hcap1⟩ := hsolve ⟨inst 0 Dref, hwr⟩ rfl
  let j0 : Fin algS.1.k := ⟨0, by omega⟩
  let x : ℝ → ℝ := fun t => (algS.1.γ (inst 0 Dref) j0 t) 0
  have hγlip : ∀ w, WellFormed axes w → ∀ j s t, 0 ≤ s → s ≤ t →
      |(algS.1.γ w j t) 0 - (algS.1.γ w j s) 0| ≤ t - s := by
    intro w hw j s t hs hst
    have h := hspeed w hw j s t hs hst
    have := abs_coord_le_dist (algS.1.γ w j t) (algS.1.γ w j s)
    rw [dist_comm] at this
    linarith
  have hx0 : x 0 = 0 := by
    show (algS.1.γ (inst 0 Dref) j0 0) 0 = 0
    rw [hstart _ hwr j0]; rfl
  have hlip : ∀ s t, 0 ≤ s → s ≤ t → |x t - x s| ≤ t - s := hγlip _ hwr j0
  have hpos : ∀ r d t, r < 2 →
      targetPos (inst r d) t = !₂[side (inst r d) * (d + u * t), 0] := by
    intro r d t hr
    rw [targetPos_line rfl hr, targetDist_away rfl]
  have hcont : ∀ r d, r < 2 → Continuous fun t => targetPos (inst r d) t := by
    intro r d hr
    have h : (fun t => targetPos (inst r d) t) =
        fun t => (side (inst r d) * (d + u * t)) • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) := by
      funext t; rw [hpos r d t hr, linePoint_eq_smul]
    rw [h]; fun_prop
  apply alpern_pure hu hu1 hρ2 hρf x hx0 hlip
  intro σ hσ d hd1 hdD
  have hr : (if σ = 1 then 0 else 1) < 2 := by split <;> norm_num
  set r := if σ = 1 then 0 else 1 with hr_def
  have hside : side (inst r d) = σ := by
    rcases hσ with h | h
    · simp [side, inst, hr_def, h]
    · have : σ ≠ 1 := by rw [h]; norm_num
      have hr1 : r = 1 := by rw [hr_def, ite_eq_right this]
      show (if (inst r d).ray = 0 then (1 : ℝ) else -1) = σ
      rw [show (inst r d).ray = r from rfl, hr1, h]; norm_num
  have hw := hwf r d hr hd1
  obtain ⟨t, ht0', htT, hcap⟩ := hsolve ⟨inst r d, hw⟩ rfl
  have hTlt : algS.1.T (inst r d) < ρ := by
    have := hcon ⟨inst r d, hw⟩ rfl rfl
    exact lt_of_lt_of_le this (le_max_left _ _)
  have hopt : optTime (inst r d) = d / (1 - u) := optTime_away rfl
  have hoptpos : 0 < d / (1 - u) := div_pos (by linarith) hv
  have htlt : (1 - u) * t < ρ * d := by
    have h1 : t < ρ * (d / (1 - u)) := by
      have := mul_lt_mul_of_pos_right hTlt hoptpos
      rw [hopt] at htT; linarith
    rw [mul_div_assoc', lt_div_iff₀ hv] at h1
    linarith
  have hsame : SameKnown axes.knowledge (inst r d) (inst 0 Dref) :=
    ⟨rfl, rfl, fun h => by rw [hkd] at h; exact absurd h (by decide), fun _ => rfl⟩
  obtain ⟨τ, j, hτ0, hτt, -, h⟩ := first_meeting axes goal algS (inst r d) (inst 0 Dref) hw
    hwr hsame (hcont r d hr) (hcont 0 Dref (by norm_num)) t t1 ht0' ht10 hcap hcap1
  have hj : j = j0 := Fin.ext (by have := j.2; have hk1' : algS.1.k = 1 := hk1; simp [j0]; omega)
  subst hj
  rcases h with ⟨-, hm⟩ | ⟨-, hm⟩
  · refine ⟨τ, hτ0, by nlinarith, ?_⟩
    have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) hm
    simp only at h1
    rw [hpos r d τ hr, hside] at h1
    have h2 : x τ = σ * (d + u * τ) := by simpa using h1
    rw [h2, ← mul_assoc]
    rcases hσ with h | h <;> rw [h] <;> ring
  · exfalso
    have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) hm
    simp only at h1
    rw [hpos 0 Dref τ (by norm_num)] at h1
    have hs0 : side (inst 0 Dref) = 1 := by simp [side, inst]
    rw [hs0] at h1
    have h2 : (algS.1.γ (inst r d) j0 τ) 0 = Dref + u * τ := by simpa using h1
    have hb := hγlip _ hw j0 0 τ le_rfl hτ0
    rw [hstart _ hw j0] at hb
    have h0 : (0 : EuclideanSpace ℝ (Fin 2)) 0 = 0 := rfl
    rw [h2, h0, sub_zero, sub_zero] at hb
    have hτD : τ < Dref := by
      have : (1 - u) * τ ≤ (1 - u) * t := mul_le_mul_of_nonneg_left hτt hv.le
      have h3 : ρ * d ≤ ρ * Dmax := mul_le_mul_of_nonneg_left hdD (by linarith)
      have h4 : (1 - u) * τ < ρ * Dmax := by linarith
      have h5 : τ < ρ * Dmax / (1 - u) := by rw [lt_div_iff₀ hv]; linarith
      linarith
    have : 0 ≤ u * τ := mul_nonneg hu hτ0
    have := le_abs_self (Dref + u * τ)
    linarith

namespace Rows

/-- **[Alpern2003Theory]**: one robot, `u` known, the lower bound `(3+u)²/(1-u)²`. -/
theorem obligation_lb_Alpern2003Theory_line_one_away_speed_0 :
    Claims.moving_target_search.obligation_lb_Alpern2003Theory_line_one_away_speed_0
      model_line_one_away_speed model_line_one_away_speed_assumptions :=
  away_lower_alpern axes_line_one_away_speed familyGoal rfl rfl rfl rfl

/-- **The optimality of `(3+u)²/(1-u)²`** for one robot that knows `u`: the zigzag of
`Strategies.lean` and the lower bound. -/
theorem obligation_optimal_time_line_one_away_speed :
    Claims.moving_target_search.obligation_optimal_time_line_one_away_speed
      model_line_one_away_speed model_line_one_away_speed_assumptions :=
  ⟨away_speed_zigzag_upper axes_line_one_away_speed familyGoal 1 rfl rfl rfl rfl,
    away_lower_alpern axes_line_one_away_speed familyGoal rfl rfl rfl rfl⟩

/-- **[Alpern2003Theory]**: one robot that knows nothing, the lower bound `(3+u)²/(1-u)²`
(for every speed; knowing less only helps the adversary). -/
theorem obligation_lb_Alpern2003Theory_line_one_away_none_1 :
    Claims.moving_target_search.obligation_lb_Alpern2003Theory_line_one_away_none_1
      model_line_one_away_none model_line_one_away_none_assumptions :=
  away_lower_alpern axes_line_one_away_none familyGoal rfl rfl rfl rfl

end Rows

end MobilityMatters.Survey.MovingTargetSearch.Proofs
