module

public import MobilityMatters.Survey.MovingTargetSearch.AlpernLower

@[expose] public section

/-!
# Moving-target search: one robot, target moving toward the origin, speed known — the lower bound

[Coleman2022Line] Theorem 9 (NoDistance/Toward): every strategy of one robot that knows the
speed `v` of a target moving toward the origin (and not its distance) has competitive ratio at
least `1 + 1/v` for `v ≥ 1/3`, and `(3−v)²/(1+v)² = 1 + 8(1−v)/(1+v)²` for `v < 1/3`.

The source takes `β = lim inf t/|X(t)|` and places a target at the edge of the cone.  Here the
`lim inf` is replaced by a backward iteration (the method of `EvacuationRows/LineF2FLower.lean`):
if the robot is at `σx(s) = D` at time `s`, the target at `d' = k(s+D)` on the other side
(`k = 1/(ρ'−1)`) cannot be met after `s`, so it was met at some `τ < s` at the distance
`D' = d' − vτ`; and `D'/τ` exceeds `D/s` by a fixed `δ > 0`
(`Q(θ) = k(1+θ)² + θ² − (1−v)θ − v ≥ δ`, `toward_Q_ge`).  For `v ≥ 1` one step is already
contradictory.
-/

namespace MobilityMatters.Survey.MovingTargetSearch.TowardSpeedLower

open MobilityMatters.Formalization
open MobilityMatters.Search
open MobilityMatters.Assemble.MovingTarget
open MobilityMatters.Survey.MovingTargetSearch.Models
open MobilityMatters.Survey.MovingTargetSearch.Proofs

/-! ## 1. The constants -/

/-- The survey's bound. -/
noncomputable def fT (v : ℝ) : ℝ :=
  if v ≥ 1 / 3 then 1 + 1 / v else (3 - v) ^ 2 / (1 + v) ^ 2

/-- A ratio strictly between `ρ` and the bound. -/
noncomputable def rho' (v ρ : ℝ) : ℝ := (ρ + fT v) / 2

/-- `k = 1/(ρ'−1)`. -/
noncomputable def kk (v ρ : ℝ) : ℝ := 1 / (rho' v ρ - 1)

/-- The gain of one step. -/
noncomputable def gain (v ρ : ℝ) : ℝ :=
  if v ≥ 1 / 3 then kk v ρ - v
  else (8 * kk v ρ * (1 - v) - (1 + v) ^ 2) / (4 * (kk v ρ + 1))

/-- The number of steps. -/
noncomputable def nSteps (v ρ : ℝ) : ℕ := ⌈1 / gain v ρ⌉₊ + 1

/-- The factor by which the times may shrink at one step. -/
noncomputable def lam (v ρ : ℝ) : ℝ := min (kk v ρ / (1 + v)) 1

/-- The starting time. -/
noncomputable def startS (v ρ : ℝ) : ℝ := 1 / (kk v ρ * lam v ρ ^ nSteps v ρ) + 1

/-- The farthest target the adversary uses. -/
noncomputable def towardDmax (v ρ : ℝ) : ℝ := 2 * kk v ρ * startS v ρ + 1

section facts

set_option linter.unusedSectionVars false

variable {v ρ : ℝ} (hv : 0 ≤ v) (hρ1 : 1 < ρ) (hρf : ρ < fT v)
include hv hρ1 hρf

omit hv in
lemma rho'_facts : ρ < rho' v ρ ∧ rho' v ρ < fT v ∧ 1 < rho' v ρ := by
  unfold rho'; refine ⟨by linarith, by linarith, by linarith⟩

lemma kk_pos : 0 < kk v ρ := by
  have := (rho'_facts hρ1 hρf).2.2
  unfold kk; apply div_pos one_pos; linarith

/-- `ρ' k = 1 + k`. -/
lemma rho'_kk : rho' v ρ * kk v ρ = 1 + kk v ρ := by
  have := (rho'_facts hρ1 hρf).2.2
  unfold kk
  have hne : rho' v ρ - 1 ≠ 0 := by linarith
  field_simp
  ring

/-- For `v ≥ 1/3`: `k > v`. -/
lemma kk_gt_v (h3 : v ≥ 1 / 3) : v < kk v ρ := by
  have hf : fT v = 1 + 1 / v := by unfold fT; simp only [h3, ↓reduceIte]
  have hr := (rho'_facts hρ1 hρf)
  rw [hf] at hr
  have hvpos : 0 < v := by linarith
  have h1 : rho' v ρ - 1 < 1 / v := by linarith [hr.2.1]
  have h2 : 0 < rho' v ρ - 1 := by linarith [hr.2.2]
  unfold kk
  rw [lt_div_iff₀ h2]
  have := (lt_div_iff₀ hvpos).mp h1
  linarith

/-- For `v < 1/3`: the discriminant is negative. -/
lemma disc_neg (h3 : ¬ v ≥ 1 / 3) : (1 + v) ^ 2 < 8 * kk v ρ * (1 - v) := by
  have hf : fT v = (3 - v) ^ 2 / (1 + v) ^ 2 := by unfold fT; simp only [h3, ↓reduceIte]
  have hr := (rho'_facts hρ1 hρf)
  rw [hf] at hr
  have h2 : 0 < rho' v ρ - 1 := by linarith [hr.2.2]
  have hpos : 0 < (1 + v) ^ 2 := by positivity
  have h1 : (rho' v ρ - 1) * (1 + v) ^ 2 < 8 * (1 - v) := by
    have := (lt_div_iff₀ hpos).mp hr.2.1
    nlinarith
  unfold kk
  rw [show 8 * (1 / (rho' v ρ - 1)) * (1 - v) = 8 * (1 - v) / (rho' v ρ - 1) by ring,
    lt_div_iff₀ h2]
  linarith

lemma gain_pos : 0 < gain v ρ := by
  unfold gain
  split_ifs with h3
  · linarith [kk_gt_v hv hρ1 hρf h3]
  · have := disc_neg hv hρ1 hρf h3
    have := kk_pos hv hρ1 hρf
    apply div_pos <;> linarith

/-- **The gain**: `Q(θ) ≥ δ` for `θ ≥ 0`. -/
lemma toward_Q_ge (θ : ℝ) (hθ : 0 ≤ θ) (_hv1 : v < 1) :
    gain v ρ ≤ kk v ρ * (1 + θ) ^ 2 + θ ^ 2 - (1 - v) * θ - v := by
  have hk := kk_pos hv hρ1 hρf
  unfold gain
  split_ifs with h3
  · have := kk_gt_v hv hρ1 hρf h3
    have h4 : 0 ≤ (2 * kk v ρ - 1 + v) * θ := by
      apply mul_nonneg _ hθ; linarith
    nlinarith [sq_nonneg θ]
  · set k := kk v ρ
    have hk1 : 0 < k + 1 := by linarith
    rw [div_le_iff₀ (by linarith)]
    nlinarith [sq_nonneg (2 * (k + 1) * θ + (2 * k - 1 + v))]

lemma lam_pos : 0 < lam v ρ := by
  have := kk_pos hv hρ1 hρf
  unfold lam
  apply lt_min (div_pos this (by linarith)) one_pos

end facts

/-! ## 2. The iteration -/

/-- **The pure lower bound**: a trajectory that meets every target `(σ, d)`, `1 ≤ d ≤ Dmax`,
moving toward the origin at the speed `v`, within the ratio `ρ < fT v`, does not exist. -/
theorem toward_pure {v ρ : ℝ} (hv : 0 ≤ v) (hρ1 : 1 < ρ) (hρf : ρ < fT v)
    (x : ℝ → ℝ) (hx0 : x 0 = 0) (hlip : ∀ s t, 0 ≤ s → s ≤ t → |x t - x s| ≤ t - s)
    (hP : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ d, 1 ≤ d → d ≤ towardDmax v ρ →
      ∃ τ, 0 ≤ τ ∧ (1 + v) * τ < ρ * d ∧ σ * x τ + v * τ = d) : False := by
  obtain ⟨hρρ', -, hρ'1⟩ := rho'_facts hρ1 hρf
  have hk := kk_pos hv hρ1 hρf
  have hρk := rho'_kk hv hρ1 hρf
  set ρ' := rho' v ρ with hρ'def
  have hδ := gain_pos hv hρ1 hρf
  have hlm := lam_pos hv hρ1 hρf
  set k := kk v ρ with hkdef
  set δ := gain v ρ with hδdef
  set N := nSteps v ρ with hNdef
  set lm := lam v ρ with hlmdef
  set S := startS v ρ with hSdef
  have hlm1 : lm ≤ 1 := min_le_right _ _
  have hlmk : lm ≤ k / (1 + v) := min_le_left _ _
  have hxt : ∀ t, 0 ≤ t → |x t| ≤ t := fun t ht => by
    have := hlip 0 t le_rfl ht; rwa [hx0, sub_zero, sub_zero] at this
  have hlmN : 0 < lm ^ N := pow_pos hlm N
  have hS : 1 / (k * lm ^ N) + 1 = S := rfl
  have hS1 : 1 ≤ k * lm ^ N * S := by
    rw [← hS]
    have hkl : 0 < k * lm ^ N := mul_pos hk hlmN
    rw [mul_add, mul_one_div_cancel hkl.ne']
    linarith
  have hS0 : 0 < S := by
    rw [← hS]; have : 0 < 1 / (k * lm ^ N) := div_pos one_pos (mul_pos hk hlmN)
    linarith
  have hNδ : 1 < (N : ℝ) * δ := by
    have hc := Nat.le_ceil (1 / δ)
    have : (N : ℝ) = (⌈1 / δ⌉₊ : ℝ) + 1 := by rw [hNdef, nSteps]; push_cast; ring
    have h1 : 1 / δ < N := by linarith
    rwa [div_lt_iff₀ hδ] at h1
  have hDm : towardDmax v ρ = 2 * k * S + 1 := rfl
  rw [hDm] at hP
  have hkv : 1 / 3 ≤ v → v < k := fun h => kk_gt_v hv hρ1 hρf h
  have hQ' : ∀ θ : ℝ, 0 ≤ θ → v < 1 → δ ≤ k * (1 + θ) ^ 2 + θ ^ 2 - (1 - v) * θ - v :=
    fun θ hθ hv1 => toward_Q_ge hv hρ1 hρf θ hθ hv1
  clear_value ρ' k δ N lm S
  -- the step
  have hstep : ∀ s D σ, (σ = 1 ∨ σ = -1) → σ * x s = D → 0 ≤ s → s ≤ S → 0 ≤ D →
      1 ≤ k * (s + D) →
      ∃ τ, 0 ≤ τ ∧ τ < s ∧ (-σ) * x τ = k * (s + D) - v * τ ∧
        D + (k * (s + D) - v * τ) ≤ s - τ ∧ (1 + v) * τ < ρ' * (k * (s + D)) := by
    intro s D σ hσ hD hs0 hsS hD0 hd1
    have hDs : D ≤ s := by
      have := sgn_mul_le_abs (y := x s) hσ
      linarith [hxt s hs0]
    have hdD : k * (s + D) ≤ 2 * k * S + 1 := by
      have : k * (s + D) ≤ 2 * k * S := by nlinarith
      linarith
    have hσ' : -σ = 1 ∨ -σ = -1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
    obtain ⟨τ, hτ0, hτρ, hτd⟩ := hP (-σ) hσ' (k * (s + D)) hd1 hdD
    have hd0 : 0 < k * (s + D) := by linarith
    have hτρ' : (1 + v) * τ < ρ' * (k * (s + D)) := by
      have : ρ * (k * (s + D)) < ρ' * (k * (s + D)) := mul_lt_mul_of_pos_right hρρ' hd0
      linarith
    by_cases hτs : s ≤ τ
    · exfalso
      have hl := hlip s τ hs0 hτs
      have hs := sgn_mul_le_abs (y := x τ - x s) hσ'
      have e : -σ * (x τ - x s) = k * (s + D) - v * τ + D := by
        have : -σ * x s = -D := by rw [neg_mul, hD]
        rw [mul_sub, this]; linarith
      rw [e] at hs
      -- `(1+v)τ ≥ s + D + d' = ρ' d'`
      have : ρ' * (k * (s + D)) = (s + D) + k * (s + D) := by
        rw [← mul_assoc, hρk]; ring
      linarith
    · rw [not_le] at hτs
      have hl := hlip τ s hτ0 hτs.le
      have hs := sgn_mul_le_abs (y := x s - x τ) hσ
      have e : σ * (x s - x τ) = D + (k * (s + D) - v * τ) := by
        have : σ * x τ = -(k * (s + D) - v * τ) := by
          have h' : -σ * x τ = k * (s + D) - v * τ := by linarith
          linarith [neg_mul σ (x τ)]
        rw [mul_sub, hD, this]; ring
      rw [e] at hs
      exact ⟨τ, hτ0, hτs, by linarith, by linarith, hτρ'⟩
  -- the invariant
  have claim : ∀ n : ℕ, n ≤ N → ∃ s D σ, (σ = 1 ∨ σ = -1) ∧ σ * x s = D ∧ 0 ≤ s ∧ s ≤ S ∧
      S * lm ^ n ≤ s ∧ (n : ℝ) * δ * s ≤ D := by
    intro n
    induction n with
    | zero =>
      intro _
      rcases le_total 0 (x S) with h | h
      · exact ⟨S, x S, 1, Or.inl rfl, one_mul _, hS0.le, le_rfl, by simp, by simp [h]⟩
      · exact ⟨S, -x S, -1, Or.inr rfl, by ring, hS0.le, le_rfl, by simp, by simp; linarith⟩
    | succ n ih =>
      intro hn
      obtain ⟨s, D, σ, hσ, hD, hs0, hsS, hsL, hθ⟩ := ih (by omega)
      have hθ0 : 0 ≤ (n : ℝ) * δ := mul_nonneg (Nat.cast_nonneg n) hδ.le
      have hspos : 0 < s := lt_of_lt_of_le (mul_pos hS0 (pow_pos hlm n)) hsL
      have hD0 : 0 ≤ D := le_trans (mul_nonneg hθ0 hspos.le) hθ
      have hlmn : lm ^ N ≤ lm ^ n := pow_le_pow_of_le_one hlm.le hlm1 (by omega)
      have hd1 : 1 ≤ k * (s + D) := by
        have : k * lm ^ N * S ≤ k * s := by
          have h1 : lm ^ N * S ≤ s := by nlinarith
          nlinarith
        nlinarith
      obtain ⟨τ, hτ0, hτs, hτx, htr, hτρ⟩ := hstep s D σ hσ hD hs0 hsS hD0 hd1
      set d' := k * (s + D) with hd'
      set D' := d' - v * τ with hD'
      clear_value D' d'
      have hDs : D ≤ s := by
        have := sgn_mul_le_abs (y := x s) hσ
        linarith [hxt s hs0]
      by_cases hv1 : 1 ≤ v
      · exfalso
        -- `(v−1)τ ≥ d' + D − s` against `(1+v)τ < ρ' d' = (1+k)(s+D)`
        have e : ρ' * d' = (1 + k) * (s + D) := by rw [hd', ← mul_assoc, hρk]
        rw [e] at hτρ
        have hkv' : v < k := hkv (by linarith)
        have h1 : (v - 1) * ((1 + v) * τ) ≤ (v - 1) * ((1 + k) * (s + D)) :=
          mul_le_mul_of_nonneg_left hτρ.le (by linarith)
        have h2 : (1 + v) * (d' + D - s) ≤ (1 + v) * ((v - 1) * τ) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        have e1 : (1 + v) * ((v - 1) * τ) = (v - 1) * ((1 + v) * τ) := by ring
        have e2 : (v - 1) * ((1 + k) * (s + D)) - (1 + v) * (k * (s + D) + D - s) =
            -(2 * (k - v) * s + 2 * (1 + k) * D) := by ring
        have h3 : 0 < 2 * (k - v) * s + 2 * (1 + k) * D := by
          have : 0 < 2 * (k - v) * s := mul_pos (by linarith) hspos
          have : 0 ≤ 2 * (1 + k) * D := mul_nonneg (by linarith) hD0
          linarith
        rw [hd'] at h2
        linarith
      · rw [not_le] at hv1
        have hσ' : -σ = 1 ∨ -σ = -1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
        have hD'τ : D' ≤ τ := by
          have := sgn_mul_le_abs (y := x τ) hσ'
          linarith [hxt τ hτ0]
        refine ⟨τ, D', -σ, hσ', hτx, hτ0, by linarith, ?_, ?_⟩
        · -- the time shrinks at most by `lm`
          have hτd : d' / (1 + v) ≤ τ := by
            rw [div_le_iff₀ (by linarith)]; linarith
          have h1 : k * s / (1 + v) ≤ d' / (1 + v) := by
            apply div_le_div_of_nonneg_right _ (by linarith)
            rw [hd']
            have := mul_le_mul_of_nonneg_left (by linarith : s ≤ s + D) hk.le
            linarith
          have h2 : lm * s ≤ k * s / (1 + v) := by
            rw [mul_div_right_comm]; exact mul_le_mul_of_nonneg_right hlmk hspos.le
          calc S * lm ^ (n + 1) = lm * (S * lm ^ n) := by ring
            _ ≤ lm * s := mul_le_mul_of_nonneg_left hsL hlm.le
            _ ≤ τ := by linarith
        · -- the ratio gains `δ`
          set θ := (n : ℝ) * δ with hθdef
          set u := θ + δ with hu
          have hu0 : 0 ≤ u := by linarith
          have hQ := hQ' θ hθ0 hv1
          -- `(1−v)τ ≤ s − D − d'`
          have hA : (1 - v) * τ ≤ s - D - d' := by linarith
          -- `(u+v)(s−D) ≤ (1+u) d'`
          have hE : 0 ≤ (1 + u) * k * (1 + θ) - (u + v) * (1 - θ) := by
            have e : (1 + u) * k * (1 + θ) - (u + v) * (1 - θ) =
                ((k * (1 + θ) ^ 2 + θ ^ 2 - (1 - v) * θ - v) - δ) +
                  δ * (k * (1 + θ) + θ) := by rw [hu]; ring
            have h0 : 0 ≤ δ * (k * (1 + θ) + θ) :=
              mul_nonneg hδ.le (by have := mul_nonneg hk.le (by linarith : (0:ℝ) ≤ 1 + θ); linarith)
            rw [e]; linarith
          have hB : (u + v) * (s - D) ≤ (1 + u) * d' := by
            have key : (1 + u) * (k * (s + D)) - (u + v) * (s - D) =
                s * ((1 + u) * k * (1 + θ) - (u + v) * (1 - θ)) +
                  (D - θ * s) * ((1 + u) * k + (u + v)) := by ring
            have h1 : 0 ≤ s * ((1 + u) * k * (1 + θ) - (u + v) * (1 - θ)) :=
              mul_nonneg hspos.le hE
            have h2 : 0 ≤ (D - θ * s) * ((1 + u) * k + (u + v)) := by
              apply mul_nonneg (by linarith)
              have : 0 ≤ (1 + u) * k := mul_nonneg (by linarith) hk.le
              linarith
            rw [hd']
            linarith
          have huv : 0 ≤ u + v := by linarith
          have hC : (1 - v) * ((u + v) * τ) ≤ (1 - v) * d' := by
            have h1 : (u + v) * ((1 - v) * τ) ≤ (u + v) * (s - D - d') :=
              mul_le_mul_of_nonneg_left hA huv
            calc (1 - v) * ((u + v) * τ) = (u + v) * ((1 - v) * τ) := by ring
              _ ≤ (u + v) * (s - D - d') := h1
              _ = (u + v) * (s - D) - (u + v) * d' := by ring
              _ ≤ (1 + u) * d' - (u + v) * d' := by linarith
              _ = (1 - v) * d' := by ring
          have hD2 : (u + v) * τ ≤ d' := le_of_mul_le_mul_left hC (by linarith)
          have : ((n + 1 : ℕ) : ℝ) * δ = u := by push_cast; rw [hu, hθdef]; ring
          rw [this, hD']
          linarith
  obtain ⟨s, D, σ, hσ, hD, hs0, -, hsL, hθ⟩ := claim N le_rfl
  have hspos : 0 < s := lt_of_lt_of_le (mul_pos hS0 hlmN) hsL
  have hDs : D ≤ s := by
    have := sgn_mul_le_abs (y := x s) hσ
    linarith [hxt s hs0]
  have : s < (N : ℝ) * δ * s := by
    calc s = 1 * s := (one_mul s).symm
      _ < (N : ℝ) * δ * s := mul_lt_mul_of_pos_right hNδ hspos
  linarith

/-! ## 3. The generated model -/

lemma fT_gt_one {v : ℝ} (hv : 0 ≤ v) : 1 < fT v := by
  unfold fT
  split_ifs with h
  · have : 0 < 1 / v := by apply div_pos one_pos; linarith
    linarith
  · rw [not_le] at h
    rw [lt_div_iff₀ (by positivity)]
    nlinarith

/-- **[Coleman2022Line] Theorem 9 at one speed**: the proof uses the goal only on the instances
of the speed of `w0` (hub task 284, R1). -/
theorem toward_speed_lower_at (axes : MTAxes) (goal : MTGoal) (hrob : axes.robots = .one)
    (hdom : axes.domain = .line) (hdir : axes.direction = .toward)
    (hkd : knowsDistance axes.knowledge = false) (algS : (assemble axes goal).Algo)
    (w0 : (assemble axes goal).World)
    (hsolve : ∀ w, (assemble axes goal).admits algS w →
      (assemble axes goal).realParam .targetSpeed w = (assemble axes goal).realParam .targetSpeed w0 →
      (assemble axes goal).Solves algS w) :
    ∀ ε > 0, ∃ w : (assemble axes goal).World, (assemble axes goal).admits algS w ∧
      (assemble axes goal).realParam .targetSpeed w = (assemble axes goal).realParam .targetSpeed w0 ∧
      fT ((assemble axes goal).realParam .targetSpeed w0) - ε ≤ (assemble axes goal).cost algS w := by
  intro ε hε
  by_contra hcon
  push Not at hcon
  obtain ⟨hk, hstart, hspeed, -, -⟩ := algS.2
  have hk1 : algS.1.k = 1 := by have := hk; rw [hrob] at this; exact this
  have hu : 0 ≤ w0.1.u := w0.2.2.2.2.2.1
  set u := w0.1.u with hu_def
  have hf1 := fT_gt_one hu
  set ρ := max (fT u - ε) ((1 + fT u) / 2) with hρ_def
  have hρ1 : 1 < ρ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hρf : ρ < fT u := max_lt (by linarith) (by linarith)
  set Dmax := towardDmax u ρ with hDmax_def
  have hDmax0 : 0 ≤ Dmax := by
    have hk' := kk_pos hu hρ1 hρf
    have hl := lam_pos hu hρ1 hρf
    have hS : 0 < startS u ρ := by
      unfold startS
      have : 0 < 1 / (kk u ρ * lam u ρ ^ nSteps u ρ) :=
        div_pos one_pos (mul_pos hk' (pow_pos hl _))
      linarith
    rw [hDmax_def]; unfold towardDmax
    have := mul_pos (mul_pos two_pos hk') hS
    linarith
  set Dref := ρ * Dmax + 1 with hDref_def
  have hDref1 : 1 ≤ Dref := by
    have : 0 ≤ ρ * Dmax := mul_nonneg (by linarith) hDmax0
    linarith
  let inst : ℕ → ℝ → MTInstance := fun r d => ⟨algS.1.k, 2, r, true, d, u⟩
  have hwf : ∀ r d, r < 2 → 1 ≤ d → WellFormed axes (inst r d) := by
    intro r d hr hd
    refine ⟨hk, ?_, ?_, hd, hu, fun h => Bool.noConfusion h⟩
    · rw [hdom]; exact ⟨rfl, hr⟩
    · rw [hdir]; rfl
  have hwr := hwf 0 Dref (by norm_num) hDref1
  obtain ⟨t1, ht10, -, hcap1⟩ := hsolve ⟨inst 0 Dref, hwr⟩ rfl rfl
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
      targetPos (inst r d) t = !₂[side (inst r d) * (d - u * t), 0] := by
    intro r d t hr
    rw [targetPos_line rfl hr, targetDist_toward rfl]
  have hcont : ∀ r d, r < 2 → Continuous fun t => targetPos (inst r d) t := by
    intro r d hr
    have h : (fun t => targetPos (inst r d) t) =
        fun t => (side (inst r d) * (d - u * t)) • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) := by
      funext t; rw [hpos r d t hr, linePoint_eq_smul]
    rw [h]; fun_prop
  apply toward_pure hu hρ1 hρf x hx0 hlip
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
  obtain ⟨t, ht0', htT, hcap⟩ := hsolve ⟨inst r d, hw⟩ rfl rfl
  have hTlt : algS.1.T (inst r d) < ρ := by
    have := hcon ⟨inst r d, hw⟩ rfl rfl
    exact lt_of_lt_of_le this (le_max_left _ _)
  have hopt : optTime (inst r d) = d / (1 + u) := optTime_toward rfl
  have hoptpos : 0 < d / (1 + u) := div_pos (by linarith) (by linarith)
  have htlt : (1 + u) * t < ρ * d := by
    have h1 : t < ρ * (d / (1 + u)) := by
      have := mul_lt_mul_of_pos_right hTlt hoptpos
      rw [hopt] at htT; linarith
    rw [mul_div_assoc', lt_div_iff₀ (by linarith)] at h1
    linarith
  have hsame : SameKnown axes.knowledge (inst r d) (inst 0 Dref) :=
    ⟨rfl, rfl, fun h => by rw [hkd] at h; exact absurd h (by decide), fun _ => rfl⟩
  obtain ⟨τ, j, hτ0, hτt, -, h⟩ := first_meeting axes goal algS (inst r d) (inst 0 Dref) hw
    hwr hsame (hcont r d hr) (hcont 0 Dref (by norm_num)) t t1 ht0' ht10 hcap hcap1
  have hj : j = j0 := Fin.ext (by have := j.2; have hk1' : algS.1.k = 1 := hk1; simp [j0]; omega)
  subst hj
  have hτlt : (1 + u) * τ < ρ * d := by
    have : (1 + u) * τ ≤ (1 + u) * t := mul_le_mul_of_nonneg_left hτt (by linarith)
    linarith
  rcases h with ⟨-, hm⟩ | ⟨-, hm⟩
  · refine ⟨τ, hτ0, hτlt, ?_⟩
    have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) hm
    simp only at h1
    rw [hpos r d τ hr, hside] at h1
    have h2 : x τ = σ * (d - u * τ) := by simpa using h1
    rw [h2, ← mul_assoc]
    rcases hσ with h | h <;> rw [h] <;> ring
  · exfalso
    have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) hm
    simp only at h1
    rw [hpos 0 Dref τ (by norm_num)] at h1
    have hs0 : side (inst 0 Dref) = 1 := by simp [side, inst]
    rw [hs0] at h1
    have h2 : (algS.1.γ (inst r d) j0 τ) 0 = Dref - u * τ := by simpa using h1
    have hb := hγlip _ hw j0 0 τ le_rfl hτ0
    rw [hstart _ hw j0] at hb
    have h0 : (0 : EuclideanSpace ℝ (Fin 2)) 0 = 0 := rfl
    rw [h2, h0, sub_zero, sub_zero] at hb
    have h3 : ρ * d ≤ ρ * Dmax := mul_le_mul_of_nonneg_left hdD (by linarith)
    have := le_abs_self (Dref - u * τ)
    have : u * τ ≥ 0 := mul_nonneg hu hτ0
    nlinarith

/-- **The lower bound of [Coleman2022Line] Theorem 9**, for one robot on the line, a target
moving toward the origin, the robot not knowing the distance (it may know the speed). -/
theorem toward_speed_lower (axes : MTAxes) (goal : MTGoal) (hrob : axes.robots = .one)
    (hdom : axes.domain = .line) (hdir : axes.direction = .toward)
    (hkd : knowsDistance axes.knowledge = false) :
    RNeedsAt (assemble axes goal) (fun w => (assemble axes goal).realParam .targetSpeed w)
      (fun _ => True) (fun w => fT ((assemble axes goal).realParam .targetSpeed w)) := by
  intro algS hsolve w0 _ _ ε hε
  exact toward_speed_lower_at axes goal hrob hdom hdir hkd algS w0 (fun w hw _ => hsolve w hw) ε hε

/-- **[Coleman2022Line] Theorem 9, the generated row** — PROVED, exactly as generated. -/
theorem obligation_lb_Coleman2022Line_line_one_toward_speed_0 :
    Claims.moving_target_search.obligation_lb_Coleman2022Line_line_one_toward_speed_0
      model_line_one_toward_speed model_line_one_toward_speed_assumptions := by
  have h := toward_speed_lower axes_line_one_toward_speed familyGoal rfl rfl rfl rfl
  intro algS hsolve w0 hadm _ ε hε
  exact h algS hsolve w0 hadm trivial ε hε

/-- **The optimality** — PROVED: the zigzag/waiting strategy of `Strategies.lean`
(`toward_speed_zigzag_upper`) and the lower bound above. -/
theorem obligation_optimal_time_line_one_toward_speed :
    Claims.moving_target_search.obligation_optimal_time_line_one_toward_speed
      model_line_one_toward_speed model_line_one_toward_speed_assumptions :=
  ⟨Rows.obligation_Coleman2022Line_line_one_toward_speed_0,
    obligation_lb_Coleman2022Line_line_one_toward_speed_0⟩

/-! ## 4. The `toward`/`none` lower bound in its corrected reading (defect queue, item 12)

The generated rows `obligation_lb_*_toward_none_0` read the speed **after** the slack `ε`, which
makes them true for every strategy (`TowardNoneDegenerate.degenerate_lb`).  The source's reading
([Coleman2022Line] Theorem 18) fixes the speed first.  For one robot it follows from
`toward_speed_lower` with the speed `1` (where the bound is `1 + 1/1`); this theorem is ready for
the restated row and is **not** a booking of the current one. -/

/-- The corrected statement, for one robot that knows nothing: the speed `u₀ = 1`; the goal is
asked only on the instances with `0 < u` (hub task 284, R1). -/
theorem toward_none_one_fixed :
    ∀ alg : model_line_one_toward_none.Algo,
      (∃ w : model_line_one_toward_none.World, model_line_one_toward_none.admits alg w ∧
        (0 : ℝ) < model_line_one_toward_none.realParam .targetSpeed w) →
      (∀ w : model_line_one_toward_none.World, model_line_one_toward_none.admits alg w →
        (0 : ℝ) < model_line_one_toward_none.realParam .targetSpeed w →
        model_line_one_toward_none.Solves alg w) →
      ∃ u₀ : ℝ, 0 < u₀ ∧ ∀ ε > 0, ∃ w : model_line_one_toward_none.World,
        model_line_one_toward_none.admits alg w ∧
        model_line_one_toward_none.realParam .targetSpeed w = u₀ ∧
        (1 : ℝ) + 1 / u₀ - ε ≤ model_line_one_toward_none.cost alg w := by
  intro alg _ hsol
  refine ⟨1, one_pos, fun ε hε => ?_⟩
  have hwf : WellFormed axes_line_one_toward_none ⟨alg.1.k, 2, 0, true, 1, 1⟩ :=
    ⟨alg.2.1, ⟨rfl, by norm_num⟩, rfl, le_rfl, zero_le_one, fun h => Bool.noConfusion h⟩
  have h := toward_speed_lower_at axes_line_one_toward_none familyGoal rfl rfl rfl rfl alg
    ⟨_, hwf⟩ (fun w hw hu => hsol w hw (by
      change (0 : ℝ) < (assemble axes_line_one_toward_none familyGoal).realParam .targetSpeed w
      rw [hu]; exact one_pos)) ε hε
  obtain ⟨w, hw, hp, hc⟩ := h
  refine ⟨w, hw, hp, ?_⟩
  have hf : fT 1 = 1 + 1 / 1 := by unfold fT; norm_num
  change fT 1 - ε ≤ _ at hc
  rw [hf] at hc
  exact hc

/-- **[Coleman2022Line] Theorem 18, the restated generated row** (speed before `ε`, fix queue
11 Nov 2026) — PROVED, from `toward_none_one_fixed` (the speed `1`, where Theorem 9's bound is
`1 + 1/1`). -/
theorem obligation_lb_Coleman2022Line_line_one_toward_none_0 :
    Claims.moving_target_search.obligation_lb_Coleman2022Line_line_one_toward_none_0
      model_line_one_toward_none model_line_one_toward_none_assumptions :=
  toward_none_one_fixed

/-- **The optimality of `1 + 1/u`** for one robot that knows nothing — PROVED: the waiting robot
(`Rows.obligation_Coleman2022Line_line_one_toward_none_0`) and the row above. -/
theorem obligation_optimal_time_line_one_toward_none :
    Claims.moving_target_search.obligation_optimal_time_line_one_toward_none
      model_line_one_toward_none model_line_one_toward_none_assumptions :=
  ⟨Rows.obligation_Coleman2022Line_line_one_toward_none_0, toward_none_one_fixed⟩

end MobilityMatters.Survey.MovingTargetSearch.TowardSpeedLower

#print axioms MobilityMatters.Survey.MovingTargetSearch.TowardSpeedLower.obligation_lb_Coleman2022Line_line_one_toward_speed_0
#print axioms MobilityMatters.Survey.MovingTargetSearch.TowardSpeedLower.obligation_optimal_time_line_one_toward_speed
#print axioms MobilityMatters.Survey.MovingTargetSearch.TowardSpeedLower.toward_none_one_fixed
#print axioms MobilityMatters.Survey.MovingTargetSearch.TowardSpeedLower.obligation_lb_Coleman2022Line_line_one_toward_none_0
#print axioms MobilityMatters.Survey.MovingTargetSearch.TowardSpeedLower.obligation_optimal_time_line_one_toward_none
