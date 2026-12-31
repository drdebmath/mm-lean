module

public import MobilityMatters.Survey.MovingTargetSearch.Models.LineOneAwayDistance
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Order.Compact

@[expose] public section

/-!
# One robot, line, target moving away with unknown speed: the path argument of the lower bound

Shared by the rows `line_one_away_distance` and `line_one_away_none` of [Coleman2024Linear]
(Theorem 1, p. 5; Section 1.3, p. 4; end of Section 3, p. 18).  The declarations up to
`exists_path` were moved without change from `Rows/LineOneAwayDistance.lean` (hub task 6091) and
keep their namespace; `ratio_false` is the common last step of the two rows.  The proof is
explained in the docstring of `Rows/LineOneAwayDistance.lean`.

## Status

| source | Lean name | status |
|---|---|---|
| [Coleman2024Linear] Lemmas 1-3, p. 5-6 (role of) | `ev_cross`, `step_back` | PROVED (for every unit-speed path, not only zigzags; not the paper's statements) |
| [Coleman2024Linear] Lemma 4, p. 7 (role of) | `chain_false` | PROVED (finite form; not the paper's statement) |
| [Coleman2024Linear] Thm 1, p. 5, for one strategy and one `d` | `ratio_false` | PROVED (hypotheses: `Admissible axes_line_one_away_distance alg`, `1 ≤ d`, capture within the ratio `alg.T`, `0 < ε`, and `alg.T ≤ C M^{4-ε}` for `M ≥ X₀`) |
-/

namespace MobilityMatters.Survey.MovingTargetSearch.RowsLineOneAwayDistance

open MobilityMatters.Formalization
open MobilityMatters.Search
open MobilityMatters.Assemble.MovingTarget
open MobilityMatters.Assemble.Search (dist_line)
open MobilityMatters.Survey.MovingTargetSearch.Models

/-! ## The evasiveness caught by a path -/

/-- The **evasiveness** `1/(1-u)` of the target of side `σ` and initial distance `d` on which the path
`x` stands at time `s`. -/
noncomputable def ev (x : ℝ → ℝ) (d σ s : ℝ) : ℝ := s / (d + s - σ * x s)

/-- On either side, a unit-speed path from the origin is at most `t - s` further at `t` than at `s`. -/
lemma side_lip {x : ℝ → ℝ} (hlip : ∀ s t, 0 ≤ s → s ≤ t → |x t - x s| ≤ t - s) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    σ * x t - σ * x s ≤ t - s := by
  have h := abs_le.1 (hlip s t hs hst)
  rcases hσ with rfl | rfl <;> linarith [h.1, h.2]

/-- The denominator of `ev` is at least `d`. -/
lemma ev_den {x : ℝ → ℝ} {d : ℝ} (hx0 : x 0 = 0)
    (hlip : ∀ s t, 0 ≤ s → s ≤ t → |x t - x s| ≤ t - s) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) {s : ℝ} (hs : 0 ≤ s) : d ≤ d + s - σ * x s := by
  have h := side_lip hlip hσ le_rfl hs
  rw [hx0] at h
  linarith

/-- The defining equation of `ev`. -/
lemma ev_mul {x : ℝ → ℝ} {d : ℝ} (hd : 1 ≤ d) (hx0 : x 0 = 0)
    (hlip : ∀ s t, 0 ≤ s → s ≤ t → |x t - x s| ≤ t - s) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) {s : ℝ} (hs : 0 ≤ s) :
    ev x d σ s * (d + s - σ * x s) = s := by
  have h := ev_den (d := d) hx0 hlip hσ hs
  exact div_mul_cancel₀ _ (by linarith)

/-- The evasiveness caught is non-negative. -/
lemma ev_nonneg {x : ℝ → ℝ} {d : ℝ} (hd : 1 ≤ d) (hx0 : x 0 = 0)
    (hlip : ∀ s t, 0 ≤ s → s ≤ t → |x t - x s| ≤ t - s) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ ev x d σ s :=
  div_nonneg hs (by linarith [ev_den (d := d) hx0 hlip hσ hs])

/-- The evasiveness caught at time `s` is at most `s`, as `d ≥ 1`. -/
lemma ev_le_time {x : ℝ → ℝ} {d : ℝ} (hd : 1 ≤ d) (hx0 : x 0 = 0)
    (hlip : ∀ s t, 0 ≤ s → s ≤ t → |x t - x s| ≤ t - s) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) {s : ℝ} (hs : 0 ≤ s) : ev x d σ s ≤ s :=
  div_le_self hs (by linarith [ev_den (d := d) hx0 hlip hσ hs])

/-- **Crossing the origin**: a path that caught a target on side `-σ` at time `s` and catches the
evasiveness `N` on side `σ` at time `t ≥ s` has `N s ≤ t`. -/
lemma ev_cross {x : ℝ → ℝ} {d : ℝ} (hd : 1 ≤ d) (hx0 : x 0 = 0)
    (hlip : ∀ s t, 0 ≤ s → s ≤ t → |x t - x s| ≤ t - s) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (h1 : 1 ≤ ev x d (-σ) s) :
    ev x d σ t * s ≤ t := by
  have hσ' : -σ = 1 ∨ -σ = -1 := by rcases hσ with rfl | rfl <;> simp
  have hds := ev_den (d := d) hx0 hlip hσ' hs
  have hms := ev_mul hd hx0 hlip hσ' hs
  have hmt := ev_mul hd hx0 hlip hσ (hs.trans hst)
  have hnt := ev_nonneg hd hx0 hlip hσ (hs.trans hst)
  have hl := side_lip hlip hσ hs hst
  have h2 : d + s - -σ * x s ≤ s := by nlinarith
  have h3 : s ≤ d + t - σ * x t := by linarith
  calc ev x d σ t * s ≤ ev x d σ t * (d + t - σ * x t) := mul_le_mul_of_nonneg_left h3 hnt
    _ = t := hmt

/-- A unit-speed path is continuous. -/
lemma continuousOn_of_speed {X : Type} [PseudoMetricSpace X] {γ : ℝ → X}
    (h : ∀ s t, 0 ≤ s → s ≤ t → dist (γ s) (γ t) ≤ t - s) : ContinuousOn γ (Set.Ici 0) := by
  rw [Metric.continuousOn_iff]
  intro b hb e he
  refine ⟨e, he, fun a ha hab => ?_⟩
  rw [Real.dist_eq] at hab
  rcases le_total a b with hle | hle
  · have := h a b ha hle
    rw [abs_sub_comm, abs_of_nonneg (by linarith)] at hab
    linarith
  · have := h b a hb hle
    rw [abs_of_nonneg (by linarith)] at hab
    rw [dist_comm]; linarith

/-- **One step back.**  If the path catches every target of evasiveness `M ≥ X` by the time
`K M M^k`, then from a large time `t` at which it catches a target on side `-σ` there is an earlier
time `s` at which it catches an evasiveness `F ≥ 1` on side `σ` with `t ≤ K 2^k F^k`. -/
lemma step_back {x : ℝ → ℝ} {d K X k : ℝ} (hd : 1 ≤ d) (hx0 : x 0 = 0)
    (hlip : ∀ s t, 0 ≤ s → s ≤ t → |x t - x s| ≤ t - s) (hX : 1 ≤ X)
    (hP : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ M, X ≤ M →
      ∃ τ, 0 ≤ τ ∧ τ ≤ K * M * M ^ k ∧ σ * x τ = d + (1 - 1 / M) * τ)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {t : ℝ} (ht : 0 ≤ t) (h1 : 1 ≤ ev x d (-σ) t)
    (hbig : K * 2 ^ k * X ^ k < t) :
    ∃ s, 0 ≤ s ∧ s ≤ t ∧ 1 ≤ ev x d σ s ∧ t ≤ K * 2 ^ k * ev x d σ s ^ k := by
  have hcx : ContinuousOn x (Set.Ici 0) := continuousOn_of_speed (fun s t hs hst => by
    rw [dist_comm, Real.dist_eq]; exact hlip s t hs hst)
  have hcont : ContinuousOn (ev x d σ) (Set.Icc 0 t) := by
    have hcx' := hcx.mono (Set.Icc_subset_Ici_self : Set.Icc 0 t ⊆ Set.Ici 0)
    unfold ev
    refine continuousOn_id.div ((continuousOn_const.add continuousOn_id).sub
      (continuousOn_const.mul hcx')) (fun s hs => ?_)
    have := ev_den (d := d) hx0 hlip hσ hs.1
    have hpos : 0 < d + s - σ * x s := by linarith
    exact hpos.ne'
  obtain ⟨s, hs, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 ht) hcont
  set F := ev x d σ s with hF
  set G := max F X with hG
  have hGX : X ≤ G := le_max_right _ _
  have hGF : F ≤ G := le_max_left _ _
  have hM0 : 0 < 2 * G := by linarith
  obtain ⟨τ, hτ0, hτle, hτ⟩ := hP σ hσ (2 * G) (by linarith)
  have hτpos : 0 < τ := by
    rcases hτ0.eq_or_lt with h | h
    · rw [← h, hx0] at hτ; linarith
    · exact h
  have hevτ : ev x d σ τ = 2 * G := by
    unfold ev
    rw [hτ, show d + τ - (d + (1 - 1 / (2 * G)) * τ) = τ / (2 * G) by ring]
    field_simp
  have htτ : t < τ := by
    by_contra hle
    have h : ev x d σ τ ≤ F := hmax (show τ ∈ Set.Icc 0 t from ⟨hτ0, not_lt.1 hle⟩)
    rw [hevτ] at h
    linarith
  have hc := ev_cross hd hx0 hlip hσ ht htτ.le h1
  rw [hevτ] at hc
  have h4 : t ≤ K * (2 * G) ^ k := by
    have : 2 * G * t ≤ 2 * G * (K * (2 * G) ^ k) := by
      calc 2 * G * t ≤ τ := hc
        _ ≤ _ := hτle
        _ = _ := by ring
    exact le_of_mul_le_mul_left this hM0
  rw [Real.mul_rpow (by norm_num) (by linarith), ← mul_assoc] at h4
  have hXF : X ≤ F := by
    by_contra hlt
    rw [hG, max_eq_right (not_le.1 hlt).le] at h4
    linarith
  rw [hG, max_eq_left hXF] at h4
  exact ⟨s, hs.1, hs.2, hX.trans hXF, h4⟩

/-! ## The chain -/

/-- **The chain cannot go on.**  `a ≥ b` are consecutive times of the chain, in logarithms `A ≥ L`;
the quotient `L/A` falls by `η` at each step back. -/
lemma chain_false {g : ℝ → ℝ → ℝ} {B η : ℝ} (hB : 0 < B) (hη : 0 < η)
    (hstep : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ b, 1 ≤ b → 1 ≤ g σ b → B ≤ Real.log b →
      ∃ c, 1 ≤ c ∧ 1 ≤ g (-σ) c ∧ (1 + η) ^ 2 / 4 * Real.log b ≤ Real.log (g (-σ) c) ∧
        Real.log (g (-σ) c) ≤ Real.log c ∧ Real.log c ≤ Real.log b - Real.log (g σ b)) :
    ∀ n : ℕ, ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ A b, 0 < A → 1 ≤ b → 1 ≤ g σ b →
      (1 + η) ^ 2 / 4 * A ≤ Real.log (g σ b) → B * 4 ^ n ≤ Real.log b →
      Real.log b ≤ n * η * A → False := by
  intro n
  induction n with
  | zero =>
    intro σ _ A b _ _ _ _ h1 h2
    simp at h1 h2
    linarith
  | succ n ih =>
    intro σ hσ A b hA hb hg hq h1 h2
    have h4 : (1 : ℝ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
    have hBn : B ≤ B * 4 ^ n := le_mul_of_one_le_right hB.le h4
    rw [pow_succ] at h1
    have hBb : B ≤ Real.log b := by nlinarith
    obtain ⟨c, hc1, hgc, hqc, hgle, hcle⟩ := hstep σ hσ b hb hg hBb
    have hσ' : -σ = 1 ∨ -σ = -1 := by rcases hσ with rfl | rfl <;> simp
    have hL : 0 < Real.log b := by linarith
    refine ih (-σ) hσ' (Real.log b) c hL hc1 hgc hqc ?_ ?_
    · have : 1 / 4 * Real.log b ≤ (1 + η) ^ 2 / 4 * Real.log b :=
        mul_le_mul_of_nonneg_right (by nlinarith) hL.le
      linarith
    · push_cast at h2
      set L := Real.log b
      have hsq : (1 + η) * L * A ≤ L * L + (1 + η) ^ 2 / 4 * A * A := by
        nlinarith [sq_nonneg (L - (1 + η) / 2 * A)]
      have hLL : L * L ≤ L * ((n + 1) * η * A) := mul_le_mul_of_nonneg_left h2 hL.le
      have hfin : (L - (1 + η) ^ 2 / 4 * A) * A ≤ (n * η * L) * A := by nlinarith
      have := le_of_mul_le_mul_right hfin hA
      linarith

/-- **No path** of unit speed catches, on both sides, every target of large evasiveness `M` by the
time `K M M^k`, when `k < 4`. -/
theorem path_false {x : ℝ → ℝ} {d K X k : ℝ} (hd : 1 ≤ d) (hx0 : x 0 = 0)
    (hlip : ∀ s t, 0 ≤ s → s ≤ t → |x t - x s| ≤ t - s) (hK : 1 ≤ K) (hX : 1 ≤ X) (hk : 0 < k)
    (hk4 : k < 4)
    (hP : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ M, X ≤ M →
      ∃ τ, 0 ≤ τ ∧ τ ≤ K * M * M ^ k ∧ σ * x τ = d + (1 - 1 / M) * τ) : False := by
  obtain ⟨η, hη, hqk⟩ : ∃ η : ℝ, 0 < η ∧ k * ((1 + η) ^ 2 / 4) < 1 := by
    refine ⟨(4 - k) / 12, by linarith, ?_⟩
    have h1 : (1 + (4 - k) / 12) ^ 2 ≤ 1 + 3 * ((4 - k) / 12) := by nlinarith
    have h2 : k * (1 + (4 - k) / 12) ^ 2 ≤ k * (1 + 3 * ((4 - k) / 12)) :=
      mul_le_mul_of_nonneg_left h1 hk.le
    nlinarith
  set q := (1 + η) ^ 2 / 4 with hq
  have hq4 : 1 / 4 ≤ q := by rw [hq]; nlinarith
  set K' := K * 2 ^ k with hK'
  have hK'0 : 0 < K' := by positivity
  have hX0 : 0 < X := by linarith
  have hKX : 0 < K' * X ^ k := by positivity
  have hkq : 0 < 1 - k * q := by linarith
  obtain ⟨B, hB1, hB2, hB3⟩ : ∃ B : ℝ, 1 ≤ B ∧ Real.log (K' * X ^ k) + 1 ≤ B ∧
      Real.log K' / (1 - k * q) ≤ B :=
    ⟨max 1 (max (Real.log (K' * X ^ k) + 1) (Real.log K' / (1 - k * q))), le_max_left _ _,
      (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  have hstep : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ b, 1 ≤ b → 1 ≤ ev x d σ b → B ≤ Real.log b →
      ∃ c, 1 ≤ c ∧ 1 ≤ ev x d (-σ) c ∧ q * Real.log b ≤ Real.log (ev x d (-σ) c) ∧
        Real.log (ev x d (-σ) c) ≤ Real.log c ∧
        Real.log c ≤ Real.log b - Real.log (ev x d σ b) := by
    intro σ hσ b hb hg hBb
    have hσ' : -σ = 1 ∨ -σ = -1 := by rcases hσ with rfl | rfl <;> simp
    have hb0 : 0 < b := by linarith
    have hbig : K * 2 ^ k * X ^ k < b := (Real.log_lt_log_iff hKX hb0).1 (by linarith)
    obtain ⟨c, hc0, hcb, hgc, hbc⟩ := step_back hd hx0 hlip hX hP hσ' hb0.le
      (by rwa [neg_neg]) hbig
    have hgc0 : 0 < ev x d (-σ) c := by linarith
    have hle := ev_le_time hd hx0 hlip hσ' hc0
    have hc1 : 1 ≤ c := hgc.trans hle
    have hcr := ev_cross hd hx0 hlip hσ hc0 hcb hgc
    refine ⟨c, hc1, hgc, ?_, Real.log_le_log hgc0 hle, ?_⟩
    · have h := Real.log_le_log hb0 hbc
      rw [Real.log_mul hK'0.ne' (Real.rpow_pos_of_pos hgc0 k).ne', Real.log_rpow hgc0] at h
      have h3 : Real.log K' ≤ Real.log b * (1 - k * q) :=
        (div_le_iff₀ hkq).1 (hB3.trans hBb)
      have h5 : k * (q * Real.log b) ≤ k * Real.log (ev x d (-σ) c) := by nlinarith
      exact le_of_mul_le_mul_left h5 hk
    · have h := Real.log_le_log (by positivity) hcr
      rw [Real.log_mul (by linarith) (by linarith)] at h
      linarith
  obtain ⟨n, hn⟩ := exists_nat_ge (1 / η)
  have hnη : 1 ≤ n * η := (div_le_iff₀ hη).1 hn
  -- the first time of the chain
  set M := max X (Real.exp (B * 4 ^ (n + 1))) with hM
  have hMX : X ≤ M := le_max_left _ _
  have hM0 : 0 < M := by linarith
  obtain ⟨τ, hτ0, -, hτ⟩ := hP 1 (Or.inl rfl) M hMX
  have hτpos : 0 < τ := by
    rcases hτ0.eq_or_lt with h | h
    · rw [← h, hx0] at hτ; linarith
    · exact h
  have hevτ : ev x d 1 τ = M := by
    unfold ev
    rw [hτ, show d + τ - (d + (1 - 1 / M) * τ) = τ / M by ring]
    field_simp
  have hMτ : M ≤ τ := hevτ ▸ ev_le_time hd hx0 hlip (Or.inl rfl) hτ0
  have hlogτ : B * 4 ^ (n + 1) ≤ Real.log τ :=
    (Real.le_log_iff_exp_le hτpos).2 ((le_max_right _ _).trans hMτ)
  have h4 : (1 : ℝ) ≤ 4 ^ (n + 1) := one_le_pow₀ (by norm_num)
  have hBτ : B ≤ Real.log τ := by nlinarith
  obtain ⟨c, hc1, hgc, hqc, hgle, hcle⟩ := hstep 1 (Or.inl rfl) τ (by linarith)
    (by rw [hevτ]; linarith) hBτ
  have hg0 : 0 ≤ Real.log (ev x d 1 τ) := Real.log_nonneg (by rw [hevτ]; linarith)
  have hLτ : 0 < Real.log τ := by linarith
  refine chain_false (g := ev x d) (by linarith) hη hstep n (-1) (Or.inr rfl) (Real.log τ) c hLτ hc1
    hgc hqc ?_ ?_
  · rw [pow_succ] at hlogτ
    have : 1 / 4 * Real.log τ ≤ q * Real.log τ := mul_le_mul_of_nonneg_right hq4 hLτ.le
    linarith
  · have : Real.log τ ≤ n * η * Real.log τ := le_mul_of_one_le_left hLτ.le hnη
    linarith

/-! ## The common trajectory of a strategy -/

/-- A coordinate moves at most as much as the point. -/
lemma abs_coord_le (p q : EuclideanSpace ℝ (Fin 2)) : |p 0 - q 0| ≤ dist p q := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq]
  apply Real.abs_le_sqrt
  rw [sq_abs, sq_abs]
  nlinarith [sq_nonneg (p 1 - q 1)]

/-- The instance of the adversary: one robot, ray `r`, distance `d`, evasiveness `M`. -/
noncomputable def adv (d : ℝ) (r : ℕ) (M : ℝ) : MTInstance := ⟨1, 2, r, false, d, 1 - 1 / M⟩

/-- The adversary's instances are admitted. -/
lemma adv_wf {d : ℝ} (hd : 1 ≤ d) {r : ℕ} (hr : r < 2) {M : ℝ} (hM : 1 ≤ M) :
    WellFormed axes_line_one_away_distance (adv d r M) := by
  have h0 : 0 < 1 / M := by positivity
  have h1 : 1 / M ≤ 1 := (div_le_one (by linarith)).2 hM
  exact ⟨rfl, ⟨rfl, hr⟩, rfl, hd, by simp only [adv]; linarith,
    fun _ => by simp only [adv]; linarith⟩

/-- The target of an adversary's instance. -/
lemma adv_pos (d : ℝ) {r : ℕ} (hr : r < 2) (M t : ℝ) :
    targetPos (adv d r M) t = !₂[side (adv d r M) * (d + (1 - 1 / M) * t), 0] := by
  rw [targetPos_line rfl hr]
  simp [targetDist, adv]

/-- **The common trajectory**: a strategy defines one unit-speed path on the line that meets every
target of the distance `d` no later than the strategy captures it. -/
theorem exists_path {alg : MTStrategy} (hadm : Admissible axes_line_one_away_distance alg)
    {d : ℝ} (hd : 1 ≤ d) :
    ∃ x : ℝ → ℝ, x 0 = 0 ∧ (∀ s t, 0 ≤ s → s ≤ t → |x t - x s| ≤ t - s) ∧
      ∀ r < 2, ∀ M, 1 ≤ M → ∀ t, 0 ≤ t → Captured alg (adv d r M) t →
        ∃ τ, 0 ≤ τ ∧ τ ≤ t ∧ x τ = side (adv d r M) * (d + (1 - 1 / M) * τ) := by
  obtain ⟨hk, hstart, hspeed, -, hcomm⟩ := hadm
  have hk1 : alg.k = 1 := hk
  let j : Fin alg.k := ⟨0, by omega⟩
  have hj : ∀ i : Fin alg.k, i = j := fun i => Fin.ext (by have := i.2; simp only [j]; omega)
  have hsp : ∀ w, WellFormed axes_line_one_away_distance w → ∀ s t, 0 ≤ s → s ≤ t →
      dist (alg.γ w j s) (alg.γ w j t) ≤ t - s := fun w hw s t hs hst => by
    have := hspeed w hw j s t hs hst
    rwa [one_mul] at this
  -- the reference instance for the times up to `T`
  let R : ℝ → MTInstance := fun T => adv d 0 (T / d + 2)
  have hR1 : ∀ T, 0 ≤ T → 1 ≤ T / d + 2 := fun T hT => by
    have : 0 ≤ T / d := div_nonneg hT (by linarith)
    linarith
  have hRwf : ∀ T, 0 ≤ T → WellFormed axes_line_one_away_distance (R T) :=
    fun T hT => adv_wf hd (by norm_num) (hR1 T hT)
  have hRmet : ∀ T, 0 ≤ T → ∀ v, 0 ≤ v → v ≤ T → ¬ Met alg (R T) j v := by
    intro T hT v hv hvT hmet
    have h := hsp (R T) (hRwf T hT) 0 v le_rfl hv
    have hm0 : 0 < T / d + 2 := by linarith [hR1 T hT]
    unfold Met at hmet
    rw [hstart _ (hRwf T hT), hmet, adv_pos d (by norm_num), ← linePoint_zero, dist_line] at h
    have hside : side (adv d 0 (T / d + 2)) = 1 := by simp [side, adv]
    rw [hside] at h
    have h2 := (abs_le.1 h).1
    have h3 : d ≤ v / (T / d + 2) := by
      have : (1 - 1 / (T / d + 2)) * v = v - v / (T / d + 2) := by ring
      linarith
    rw [le_div_iff₀ hm0] at h3
    have h4 : d * (T / d + 2) = T + 2 * d := by
      have : d ≠ 0 := by linarith
      field_simp
    linarith
  -- a run agrees with the reference run until it meets its target
  have hagree : ∀ r < 2, ∀ M, 1 ≤ M → ∀ T s, 0 ≤ s → s ≤ T →
      alg.γ (adv d r M) j s ≠ alg.γ (R T) j s → ∃ v, 0 ≤ v ∧ v ≤ s ∧ Met alg (adv d r M) j v := by
    intro r hr M hM T s hs hsT hne
    obtain ⟨i, v, hv0, hvs, hm | hm⟩ := (hcomm _ _ (adv_wf hd hr hM) (hRwf T (hs.trans hsT))).met
      ⟨rfl, rfl, fun _ => rfl, fun h => by simp [axes_line_one_away_distance, knowsSpeed] at h⟩
      j s hs hne
    · rw [hj i] at hm; exact ⟨v, hv0, hvs, hm⟩
    · rw [hj i] at hm
      exact absurd hm (hRmet T (hs.trans hsT) v hv0 (hvs.trans hsT))
  have hRR : ∀ s t, 0 ≤ s → s ≤ t → alg.γ (R s) j s = alg.γ (R t) j s := by
    intro s t hs hst
    by_contra hne
    obtain ⟨v, hv0, hvs, hm⟩ := hagree 0 (by norm_num) _ (hR1 s hs) t s hs hst hne
    exact hRmet s hs v hv0 hvs hm
  refine ⟨fun t => alg.γ (R t) j t 0, ?_, ?_, ?_⟩
  · show alg.γ (R 0) j 0 0 = 0
    rw [hstart _ (hRwf 0 le_rfl)]; rfl
  · intro s t hs hst
    show |alg.γ (R t) j t 0 - alg.γ (R s) j s 0| ≤ t - s
    rw [hRR s t hs hst]
    refine (abs_coord_le _ _).trans ?_
    rw [dist_comm]
    exact hsp _ (hRwf t (hs.trans hst)) s t hs hst
  · intro r hr M hM t ht hcap
    set w := adv d r M with hw
    have hwf : WellFormed axes_line_one_away_distance w := adv_wf hd hr hM
    have hct : Continuous fun v : ℝ => targetPos w v := by
      have h : (fun v : ℝ => targetPos w v) = fun v =>
          (side w * (d + (1 - 1 / M) * v)) • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) := by
        funext v
        rw [hw, adv_pos d hr]
        apply PiLp.ext
        intro i
        fin_cases i <;> simp
      rw [h]; fun_prop
    let E : Set ℝ := Set.Ici 0 ∩ (fun v => alg.γ w j v - targetPos w v) ⁻¹' {0}
    have hEm : ∀ v, v ∈ E ↔ 0 ≤ v ∧ Met alg w j v := fun v => by
      simp [E, Met, sub_eq_zero]
    have hclosed : IsClosed E :=
      ((continuousOn_of_speed (hsp w hwf)).sub hct.continuousOn).preimage_isClosed_of_isClosed
        isClosed_Ici isClosed_singleton
    have htE : t ∈ E := (hEm t).2 ⟨ht, hcap j⟩
    have hbdd : BddBelow E := ⟨0, fun v hv => hv.1⟩
    set τ := sInf E with hτ
    have hτE := (hEm τ).1 (hclosed.csInf_mem ⟨t, htE⟩ hbdd)
    have hτle : ∀ v ∈ E, τ ≤ v := fun v hv => csInf_le hbdd hv
    have hbefore : ∀ s, 0 ≤ s → s < τ → alg.γ w j s = alg.γ (R τ) j s := by
      intro s hs hsτ
      by_contra hne
      obtain ⟨v, hv0, hvs, hm⟩ := hagree r hr M hM τ s hs hsτ.le hne
      linarith [hτle v ((hEm v).2 ⟨hv0, hm⟩)]
    have hat : alg.γ w j τ = alg.γ (R τ) j τ := by
      rcases eq_or_lt_of_le hτE.1 with h0 | hpos
      · rw [← h0, hstart w hwf, hstart _ (hRwf 0 le_rfl)]
      · apply dist_le_zero.mp
        by_contra hneg
        push Not at hneg
        set D := dist (alg.γ w j τ) (alg.γ (R τ) j τ)
        set δ := min τ (D / 4)
        have hδpos : 0 < δ := lt_min hpos (by linarith)
        have hδτ : δ ≤ τ := min_le_left _ _
        have hδD : δ ≤ D / 4 := min_le_right _ _
        have hs0 : 0 ≤ τ - δ := by linarith
        have h1 := hsp w hwf (τ - δ) τ hs0 (by linarith)
        have h2 := hsp _ (hRwf τ hpos.le) (τ - δ) τ hs0 (by linarith)
        have htri := dist_triangle_left (alg.γ w j τ) (alg.γ (R τ) j τ) (alg.γ w j (τ - δ))
        rw [← hbefore (τ - δ) hs0 (by linarith)] at h2
        linarith
    refine ⟨τ, hτE.1, hτle t htE, ?_⟩
    show alg.γ (R τ) j τ 0 = _
    rw [← hat, show alg.γ w j τ = targetPos w τ from hτE.2, hw, adv_pos d hr]
    simp

/-! ## No ratio in `O(M^{4-ε})` -/

/-- **The common last step of the rows**: a strategy that is admissible for a known distance `d` and
captures the adversary's targets within its claimed ratio `alg.T` cannot claim a ratio
`≤ C M^{4-ε}` for all evasivenesses `M ≥ X₀`. -/
theorem ratio_false {alg : MTStrategy} (hadm : Admissible axes_line_one_away_distance alg)
    {d ε C X₀ : ℝ} (hd : 1 ≤ d) (hε : 0 < ε)
    (hsolve : ∀ r < 2, ∀ M, 1 ≤ M → CapturesWithin alg (adv d r M))
    (hC : ∀ r < 2, ∀ M, 1 ≤ M → X₀ ≤ M → alg.T (adv d r M) ≤ C * M ^ (4 - ε)) : False := by
  obtain ⟨x, hx0, hlip, hmeet⟩ := exists_path hadm hd
  have hC1 : 1 ≤ max C 1 := le_max_right _ _
  refine path_false (K := max C 1 * d) (X := max X₀ 1) (k := max (4 - ε) 1) hd hx0 hlip
    (by nlinarith) (le_max_right _ _) (lt_of_lt_of_le one_pos (le_max_right _ _))
    (max_lt (by linarith) (by norm_num)) ?_
  intro σ hσ M hM
  have hM1 : 1 ≤ M := (le_max_right _ _).trans hM
  have hMX : X₀ ≤ M := (le_max_left _ _).trans hM
  have hM0 : 0 < M := by linarith
  obtain ⟨r, hr, hside⟩ : ∃ r < 2, side (adv d r M) = σ := by
    rcases hσ with rfl | rfl
    · exact ⟨0, by norm_num, by simp [side, adv]⟩
    · exact ⟨1, by norm_num, by simp [side, adv]⟩
  obtain ⟨t, ht0, htT, hcap⟩ := hsolve r hr M hM1
  have hcost := hC r hr M hM1 hMX
  have hev : 1 / (1 - (1 - 1 / M)) = M := by field_simp; ring
  have hopt : optTime (adv d r M) = d * M := by
    have : optTime (adv d r M) = d * (1 / (1 - (1 - 1 / M))) := by
      simp [optTime, adv, div_eq_mul_inv]
    rw [this, hev]
  have hpow : C * M ^ (4 - ε) ≤ max C 1 * M ^ max (4 - ε) 1 :=
    mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow_of_exponent_le hM1 (le_max_left _ _))
      (Real.rpow_nonneg hM0.le _) (by linarith)
  obtain ⟨τ, hτ0, hτt, hxτ⟩ := hmeet r hr M hM1 t ht0 hcap
  refine ⟨τ, hτ0, ?_, ?_⟩
  · have hdM : 0 ≤ d * M := by positivity
    rw [hopt] at htT
    calc τ ≤ t := hτt
      _ ≤ _ := htT
      _ ≤ (max C 1 * M ^ max (4 - ε) 1) * (d * M) :=
        mul_le_mul_of_nonneg_right (hcost.trans hpow) hdM
      _ = _ := by ring
  · rw [hxτ, hside, ← mul_assoc]
    have : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    rw [this, one_mul]

end MobilityMatters.Survey.MovingTargetSearch.RowsLineOneAwayDistance
