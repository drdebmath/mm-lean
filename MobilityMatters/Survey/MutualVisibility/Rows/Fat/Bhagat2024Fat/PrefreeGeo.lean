module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.UpAngleFeas
public import MobilityMatters.Survey.MutualVisibility.Shared.DgAngle
public import MobilityMatters.Survey.MutualVisibility.Shared.DgExt
public import MobilityMatters.Survey.MutualVisibility.Shared.DAlignsidePm1
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PrefreeInv
public import MobilityMatters.Survey.MutualVisibility.Shared.DupDgSrc
public import MobilityMatters.Survey.MutualVisibility.Shared.DupDgRstep


@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): plane geometry and rule cases of the aligners (PrefreeGeo, #3721)

Sight of the least depressed robot of a side, the nearest line mate, the upward move, and the outputs
of the rule on the aligning and dodging colours.
The second pivot *Look* is our addition to [Bhagat2024Fat] §3.4 (p. 90 claims the property, that no
robot moves when an expansion starts, without a mechanism).

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] §3.4–3.5 (auxiliary; sight and upward moves) | `al_sight`, `al_line`, `al_dot` | PROVED |
| [Bhagat2024Fat] §3.4–3.5 (auxiliary; rule cases) | `al_off`, `al_src` | PROVED |

Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PrefreeGeo

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ArrangedInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertificate
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PrefreeInv

section

theorem al_v0 (x y : ℝ) : (!₂[x, y] : P) 0 = x := by simp

theorem al_v1 (x y : ℝ) : (!₂[x, y] : P) 1 = y := by simp

theorem al_ext {p q : P} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q :=
  MobilityMatters.Survey.MutualVisibility.Shared.DgExt.dg_ext h0 h1

theorem al_par (p q : P) (τ : ℝ) (i : Fin 2) : (p + τ • (q - p)) i = p i + τ * (q i - p i) := by
  simp

theorem al_pm {σ e : ℝ} (hσ : σ = 1 ∨ σ = -1) (he : e = 1 ∨ e = -1) : σ * e = 1 ∨ σ * e = -1 := by
  rcases hσ with rfl | rfl <;> rcases he with rfl | rfl <;> norm_num

theorem al_side {x c : ℝ} (h : x ≠ c) : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ 0 < e * (x - c) := by
  rcases lt_or_gt_of_ne h with h | h
  · exact ⟨-1, Or.inr rfl, by linarith⟩
  · exact ⟨1, Or.inl rfl, by linarith⟩

theorem al_abs {x c e : ℝ} (he : e = 1 ∨ e = -1) (h : 0 < e * (x - c)) : |x - c| = e * (x - c) := by
  rcases he with rfl | rfl
  · rw [abs_of_pos (by linarith)]; ring
  · rw [abs_of_neg (by linarith)]; ring

theorem al_eq_or {e s : ℝ} (he : e = 1 ∨ e = -1) (hs : s = 1 ∨ s = -1) : e = s ∨ e = -s := by
  rcases he with rfl | rfl <;> rcases hs with rfl | rfl <;> norm_num

theorem al_sgn {σ e x c : ℝ} (hσ : σ = 1 ∨ σ = -1) (he : e = 1 ∨ e = -1) (h : 0 < e * (x - c)) :
    sgn (σ * x - σ * c) = σ * e :=
  MobilityMatters.Survey.MutualVisibility.Shared.DupDgSrc.dup_sgn hσ he h

theorem al_sgn_pm {a : ℝ} (h : sgn a ≠ 0) : sgn a = 1 ∨ sgn a = -1 := by
  unfold sgn at h ⊢
  split_ifs at h ⊢
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact absurd rfl h

theorem al_align_pm (p : P) (O : Finset (P × Col)) : alignSide p O = 1 ∨ alignSide p O = -1 :=
  MobilityMatters.Survey.MutualVisibility.Shared.DAlignsidePm1.alignSide_pm1 p O

theorem al_pivX (O : Finset (P × Col)) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    s * (pivX O s - cx O) = rad O :=
  MobilityMatters.Survey.MutualVisibility.Shared.DupDgSrc.dup_pivX O hs

theorem al_dy (u z : P) : u 1 - z 1 ≤ dist u z := by
  have h := pc_dist_sq u z
  by_contra! hn
  have h1 := mul_self_lt_mul_self dist_nonneg hn
  nlinarith only [h1, h, sq_nonneg (u 0 - z 0)]

/-- The distance of two points at one height. -/
theorem al_hdist {a b : P} {e : ℝ} (he : e = 1 ∨ e = -1) (hy : a 1 = b 1)
    (h : 0 ≤ e * (a 0 - b 0)) : dist a b = e * (a 0 - b 0) := by
  have hee := sq_sigma he
  have h1 := pc_dist_sq a b
  have h2 : (dist a b - e * (a 0 - b 0)) * (dist a b + e * (a 0 - b 0)) = 0 := by
    rw [hy] at h1
    linear_combination h1 - (a 0 - b 0) ^ 2 * hee
  have h3 := dist_nonneg (x := a) (y := b)
  rcases mul_eq_zero.1 h2 with h4 | h4 <;> linarith

theorem al_unit {a : P} {u v : ℝ} (h : u ^ 2 + v ^ 2 = 1) : dist (!₂[a 0 + u, a 1 + v] : P) a = 1 := by
  have h1 := pc_dist_sq (!₂[a 0 + u, a 1 + v] : P) a
  rw [al_v0, al_v1] at h1
  have h2 : (dist (!₂[a 0 + u, a 1 + v] : P) a - 1) * (dist (!₂[a 0 + u, a 1 + v] : P) a + 1) = 0 := by
    linear_combination h1 + h
  have h3 := dist_nonneg (x := (!₂[a 0 + u, a 1 + v] : P)) (y := a)
  rcases mul_eq_zero.1 h2 with h4 | h4 <;> linarith

/-- Coordinates of a disc meeting the upper tangent of two unit discs: `(A, -B)` is the direction,
`u` the place on the tangent, `(M0, M1)` the centre. -/
theorem al_core {A B M0 M1 u D Dm : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hAB : A ^ 2 + B ^ 2 = 1)
    (hu : 0 ≤ u) (huD : u ≤ D) (hDm : 2 ≤ Dm) (hM : Dm ^ 2 = M0 ^ 2 + M1 ^ 2)
    (hc : (B + A * u - M0) ^ 2 + (A - B * u - M1) ^ 2 ≤ 1) :
    0 ≤ M0 ∧ M1 ≤ 2 ∧ -B * Dm ≤ M1 ∧ (M1 = -B * Dm → Dm ≤ D ∧ M0 = A * Dm) := by
  obtain ⟨s, hs⟩ : ∃ s, s = A * M0 - B * M1 := ⟨_, rfl⟩
  obtain ⟨ν, hν⟩ : ∃ ν, ν = B * M0 + A * M1 := ⟨_, rfl⟩
  have e0 : M0 = A * s + B * ν := by rw [hs, hν]; linear_combination (-M0) * hAB
  have e1 : M1 = -B * s + A * ν := by rw [hs, hν]; linear_combination (-M1) * hAB
  have hsn : s ^ 2 + ν ^ 2 = Dm ^ 2 := by
    rw [hs, hν]; linear_combination (M0 ^ 2 + M1 ^ 2) * hAB - hM
  have hc' : (s - u) ^ 2 + (ν - 1) ^ 2 ≤ 1 := by
    have : (s - u) ^ 2 + (ν - 1) ^ 2 = (B + A * u - M0) ^ 2 + (A - B * u - M1) ^ 2 := by
      rw [hs, hν]; linear_combination (M0 ^ 2 + M1 ^ 2 - u ^ 2 - 1) * hAB
    rw [this]; exact hc
  have hν0 : 0 ≤ ν := by nlinarith only [hc', sq_nonneg (s - u), sq_nonneg ν]
  have hs0 : 0 ≤ s := by
    by_contra! h
    have k1 := mul_nonneg hu (neg_nonneg.2 h.le)
    have k2 : s ^ 2 + ν ^ 2 ≤ 2 * ν := by nlinarith only [hc', k1, sq_nonneg u]
    have k3 : 2 ≤ ν := by nlinarith only [k2, hsn, hDm]
    have k4 := mul_nonneg hν0 (sub_nonneg.2 k3)
    nlinarith only [k2, k4, mul_pos_of_neg_of_neg h h]
  have hν2 : ν ≤ 2 := by
    by_contra! h
    have k4 := mul_pos (by linarith : 0 < ν) (sub_pos.2 h)
    nlinarith only [hc', k4, sq_nonneg (s - u)]
  have hsD : s ≤ Dm := by
    by_contra! h
    have := mul_self_lt_mul_self (by linarith : 0 ≤ Dm) h
    nlinarith only [this, hsn, sq_nonneg ν]
  have hA1 : A ≤ 1 := by
    by_contra! h
    have := mul_self_lt_mul_self (by norm_num : (0 : ℝ) ≤ 1) h
    nlinarith only [this, hAB, sq_nonneg B]
  have k1 := mul_nonneg hB (sub_nonneg.2 hsD)
  have k2 := mul_nonneg hA hν0
  refine ⟨?_, ?_, ?_, fun h => ?_⟩
  · rw [e0]; exact add_nonneg (mul_nonneg hA hs0) (mul_nonneg hB hν0)
  · have k3 := mul_nonneg hν0 (sub_nonneg.2 hA1)
    have k4 := mul_nonneg hB hs0
    rw [e1]; linarith
  · rw [e1]; linarith
  · rw [e1] at h
    have h1 : A * ν = 0 := by linarith
    have h2 : B * (Dm - s) = 0 := by linarith
    have hν00 : ν = 0 := by
      rcases mul_eq_zero.1 h1 with hA0 | h3
      · have hB0 : B ≠ 0 := by
          intro h4
          rw [hA0, h4] at hAB
          norm_num at hAB
        have h5 : Dm - s = 0 := (mul_eq_zero.1 h2).resolve_left hB0
        have h6 : Dm = s := by linarith
        rw [h6] at hsn
        exact (pow_eq_zero_iff (two_ne_zero)).1 (by linarith : ν ^ 2 = 0)
      · exact h3
    have h7 : (s - u) ^ 2 = 0 := by
      rw [hν00] at hc'
      exact le_antisymm (by linarith) (sq_nonneg _)
    have h8 := (pow_eq_zero_iff (two_ne_zero)).1 h7
    have h9 : s = Dm := by
      refine le_antisymm hsD ?_
      by_contra! h
      have := mul_self_lt_mul_self hs0 h
      rw [hν00] at hsn
      nlinarith only [this, hsn]
    refine ⟨by linarith, ?_⟩
    rw [e0, hν00, h9]
    ring

open Classical in
/-- **The least depressed robot of a side is in sight**: no centre has its height in the band of
width `2` above robot `i`; `l₀` is at or below `i`, on side `e` (or on the vertical).  Then `i` sees
a robot `f` at or below `i` on side `e` that is at most as depressed as `l₀`, and at most as far when
equally depressed. -/
theorem al_sight {k : ℕ} (c : Fin k → P) (hsep : ∀ a b, a ≠ b → 2 ≤ dist (c a) (c b))
    (i : Fin k) {e : ℝ} (he : e = 1 ∨ e = -1)
    (hno : ∀ l, c l 1 ≤ c i 1 ∨ c i 1 + 2 < c l 1) (l₀ : Fin k) (hl : l₀ ≠ i)
    (h0 : 0 ≤ e * (c l₀ 0 - c i 0)) (h1 : c l₀ 1 ≤ c i 1) :
    ∃ f, f ≠ i ∧ 0 ≤ e * (c f 0 - c i 0) ∧ c f 1 ≤ c i 1 ∧ SeesFatBoundary c i f ∧
      (c l₀ 1 - c i 1) / dist (c l₀) (c i) ≤ (c f 1 - c i 1) / dist (c f) (c i) ∧
      ((c l₀ 1 - c i 1) / dist (c l₀) (c i) = (c f 1 - c i 1) / dist (c f) (c i) →
        dist (c f) (c i) ≤ dist (c l₀) (c i)) := by
  have hee := sq_sigma he
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Fin k → ℝ, ∀ l, ρ l = (c l 1 - c i 1) / dist (c l) (c i) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : Finset (Fin k), ∀ l, l ∈ S ↔
      (l ≠ i ∧ 0 ≤ e * (c l 0 - c i 0) ∧ c l 1 ≤ c i 1) :=
    ⟨Finset.univ.filter (fun l => l ≠ i ∧ 0 ≤ e * (c l 0 - c i 0) ∧ c l 1 ≤ c i 1),
      fun l => by rw [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩⟩
  have hl₀ : l₀ ∈ S := (hS _).2 ⟨hl, h0, h1⟩
  obtain ⟨g, hg, hgm⟩ := S.exists_max_image ρ ⟨l₀, hl₀⟩
  obtain ⟨f, hf, hfm⟩ := (S.filter (fun l => ρ l = ρ g)).exists_min_image
    (fun l => dist (c l) (c i)) ⟨g, Finset.mem_filter.2 ⟨hg, rfl⟩⟩
  obtain ⟨hfS, hfg⟩ := Finset.mem_filter.1 hf
  obtain ⟨f1, f2, f3⟩ := (hS f).1 hfS
  refine ⟨f, f1, f2, f3, ?_, ?_, fun h => ?_⟩
  · have hD2 := hsep f i f1
    have hDsq := pc_dist_sq (c f) (c i)
    obtain ⟨D, hD⟩ : ∃ D, D = dist (c f) (c i) := ⟨_, rfl⟩
    rw [← hD] at hD2 hDsq
    have hD0 : 0 < D := by linarith
    obtain ⟨A, hAdef⟩ : ∃ A, A = e * (c f 0 - c i 0) / D := ⟨_, rfl⟩
    obtain ⟨B, hBdef⟩ : ∃ B, B = (c i 1 - c f 1) / D := ⟨_, rfl⟩
    have hA : 0 ≤ A := by rw [hAdef]; exact div_nonneg f2 hD0.le
    have hB : 0 ≤ B := by rw [hBdef]; exact div_nonneg (by linarith) hD0.le
    have hAD : A * D = e * (c f 0 - c i 0) := by rw [hAdef]; exact div_mul_cancel₀ _ hD0.ne'
    have hBD : B * D = c i 1 - c f 1 := by rw [hBdef]; exact div_mul_cancel₀ _ hD0.ne'
    have hAB : A ^ 2 + B ^ 2 = 1 := by
      have h2 : (A * D) ^ 2 + (B * D) ^ 2 = D ^ 2 := by
        rw [hAD, hBD, hDsq]
        linear_combination (c f 0 - c i 0) ^ 2 * hee
      have h3 : (A ^ 2 + B ^ 2 - 1) * D ^ 2 = 0 := by linear_combination h2
      have h4 := (mul_eq_zero.1 h3).resolve_right (pow_ne_zero 2 hD0.ne')
      linarith
    have hn : (e * B) ^ 2 + A ^ 2 = 1 := by linear_combination hAB + B ^ 2 * hee
    refine ⟨!₂[c i 0 + e * B, c i 1 + A], Metric.mem_sphere.2 (al_unit hn),
      !₂[c f 0 + e * B, c f 1 + A], Metric.mem_sphere.2 (al_unit hn), fun m hmi hmf =>
        Set.eq_empty_iff_forall_notMem.2 ?_⟩
    rintro w ⟨hw, hwb⟩
    obtain ⟨τ, ⟨ht0, ht1⟩, hwτ⟩ := pc_segment_parameter _ _ w hw
    have hw0 : w 0 = c i 0 + e * B + τ * (c f 0 - c i 0) := by
      rw [hwτ, al_par, al_v0, al_v0]; ring
    have hw1 : w 1 = c i 1 + A + τ * (c f 1 - c i 1) := by
      rw [hwτ, al_par, al_v1, al_v1]; ring
    have hcirc := (pc_unit_sq w (c m)).1 (Metric.mem_closedBall.1 hwb)
    have hDm := hsep m i hmi
    have hDm0 : 0 < dist (c m) (c i) := by linarith
    have k0 : B + A * (τ * D) - e * (c m 0 - c i 0) = e * (w 0 - c m 0) := by
      rw [hw0]; linear_combination τ * hAD - B * hee
    have k1 : A - B * (τ * D) - (c m 1 - c i 1) = w 1 - c m 1 := by
      rw [hw1]; linear_combination (-τ) * hBD
    obtain ⟨c1, c2, c3, c4⟩ := al_core (M0 := e * (c m 0 - c i 0)) (M1 := c m 1 - c i 1)
      (u := τ * D) (D := D) (Dm := dist (c m) (c i)) hA hB hAB (mul_nonneg ht0 hD0.le)
      (by have := mul_le_mul_of_nonneg_right ht1 hD0.le; linarith) hDm
      (by linear_combination pc_dist_sq (c m) (c i) - (c m 0 - c i 0) ^ 2 * hee)
      (by
        rw [k0, k1]
        have : (e * (w 0 - c m 0)) ^ 2 = (w 0 - c m 0) ^ 2 := by
          linear_combination (w 0 - c m 0) ^ 2 * hee
        rw [this]; exact hcirc)
    rcases hno m with hm | hm
    · have hmS : m ∈ S := (hS m).2 ⟨hmi, c1, hm⟩
      have hle := hgm m hmS
      have hfB : (c f 1 - c i 1) / D = -B := by rw [hBdef]; ring
      rw [← hfg, hρ m, hρ f, ← hD, hfB, div_le_iff₀ hDm0] at hle
      have heq := le_antisymm hle c3
      obtain ⟨c5, c6⟩ := c4 heq
      have hmin : dist (c f) (c i) ≤ dist (c m) (c i) :=
        hfm m (Finset.mem_filter.2 ⟨hmS, by
          rw [← hfg, hρ m, hρ f, ← hD, hfB, heq, mul_div_cancel_right₀ _ hDm0.ne']⟩)
      rw [← hD] at hmin
      have hDD : dist (c m) (c i) = D := le_antisymm c5 hmin
      rw [hDD] at c6 heq
      have hmf0 : c m 0 = c f 0 := by
        have h2 : e * (c m 0 - c i 0) = e * (c f 0 - c i 0) := c6.trans hAD
        rcases he with rfl | rfl <;> linarith
      have hmf1 : c m 1 = c f 1 := by linarith
      have h3 := hsep m f hmf
      rw [al_ext hmf0 hmf1, dist_self] at h3
      norm_num at h3
    · linarith
  · rw [← hρ l₀, ← hρ f, hfg]
    exact hgm _ hl₀
  · exact hfm l₀ (Finset.mem_filter.2 ⟨hl₀, by rw [hρ l₀, h, ← hρ f, hfg]⟩)

/-- **The nearest line mate** of `i` towards a line mate `l` is in sight. -/
theorem al_line {k : ℕ} (c : Fin k → P) (hsep : ∀ a b, a ≠ b → 2 ≤ dist (c a) (c b))
    (i : Fin k) {e : ℝ} (he : e = 1 ∨ e = -1)
    (hno : ∀ l, c l 1 ≤ c i 1 ∨ c i 1 + 2 < c l 1) (l : Fin k) (hl : l ≠ i)
    (hy : c l 1 = c i 1) (h0 : 0 < e * (c l 0 - c i 0)) :
    ∃ f, f ≠ i ∧ SeesFatBoundary c i f ∧ c f 1 = c i 1 ∧ 0 < e * (c f 0 - c i 0) ∧
      e * (c f 0 - c i 0) ≤ e * (c l 0 - c i 0) := by
  obtain ⟨f, f1, f2, f3, f4, f5, f6⟩ := al_sight c hsep i he hno l hl h0.le hy.le
  have hD := hsep f i f1
  have hD0 : 0 < dist (c f) (c i) := by linarith
  have hl0 : (c l 1 - c i 1) / dist (c l) (c i) = 0 := by rw [hy, sub_self, zero_div]
  rw [hl0] at f5 f6
  have hfy : c f 1 = c i 1 := by
    refine le_antisymm f3 ?_
    by_contra! h
    exact absurd f5 (not_le.2 (div_neg_of_neg_of_pos (by linarith) hD0))
  have h2 := f6 (by rw [hfy, sub_self, zero_div])
  rw [al_hdist he hfy f2, al_hdist he hy h0.le] at h2
  refine ⟨f, f1, f4, hfy, lt_of_le_of_ne f2 fun h => ?_, h2⟩
  rw [al_hdist he hfy f2, ← h] at hD
  norm_num at hD

/-- A point on an upward leg from a line mate at distance at least `7` is more than `6` away. -/
theorem al_farpt {a z q b : P} (hy : a 1 = b 1) (hR : 7 ≤ |a 0 - b 0|) (hz1 : z 1 = a 1 + 3)
    (hz0 : |z 0 - a 0| ≤ 5 / 4) (hq : q ∈ segment ℝ a z) : 6 < dist q b := by
  obtain ⟨u, ⟨hu0, hu1⟩, rfl⟩ := pc_segment_parameter _ _ _ hq
  obtain ⟨g1, g2⟩ := abs_le.1 hz0
  have k1 := mul_le_mul_of_nonneg_left g1 hu0
  have k2 := mul_le_mul_of_nonneg_left g2 hu0
  have hd := pc_dist_sq (a + u • (z - a)) b
  rw [al_par, al_par, hz1, hy] at hd
  have hX : (7 - 5 / 4 * u) * (7 - 5 / 4 * u) ≤ (a 0 + u * (z 0 - a 0) - b 0) ^ 2 := by
    rcases le_abs.1 hR with h | h
    · have := mul_self_le_mul_self (by linarith : 0 ≤ 7 - 5 / 4 * u)
        (by linarith : 7 - 5 / 4 * u ≤ a 0 + u * (z 0 - a 0) - b 0)
      nlinarith only [this]
    · have := mul_self_le_mul_self (by linarith : 0 ≤ 7 - 5 / 4 * u)
        (by linarith : 7 - 5 / 4 * u ≤ -(a 0 + u * (z 0 - a 0) - b 0))
      nlinarith only [this]
  by_contra! hn
  have h6 := mul_self_le_mul_self dist_nonneg hn
  nlinarith only [h6, hd, hX, sq_nonneg (u - 83 / 100)]

/-! ## The upward move -/

theorem al_angle (p : P) (O : Finset (P × Col)) (κ : ℝ) :
    0 ≤ upAngle p O κ ∧ upAngle p O κ ≤ Real.pi / 8 := by
  exact MobilityMatters.Survey.MutualVisibility.Shared.DgAngle.upAngle_mem_Icc p O κ

theorem al_cos (p : P) (O : Finset (P × Col)) (κ : ℝ) : 0 < Real.cos (upAngle p O κ) := by
  obtain ⟨h0, h1⟩ := al_angle p O κ
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

theorem al_up1 (p : P) (O : Finset (P × Col)) (t : ℝ) : upDest p O t 3 1 = p 1 + 3 := by
  have hc := al_cos p O (-t)
  unfold upDest
  split_ifs with h
  · rw [al_v1, div_mul_cancel₀ _ hc.ne']
  · rw [al_v1]

theorem al_up0 (p : P) (O : Finset (P × Col)) (t : ℝ) :
    upDest p O t 3 0 = p 0 ∨ upDest p O t 3 0 =
      p 0 + t * (3 / Real.cos (upAngle p O (-t))) * Real.sin (upAngle p O (-t)) := by
  unfold upDest
  split_ifs with h
  · right; rw [al_v0]
  · left; rw [al_v0]

theorem al_up (p : P) (O : Finset (P × Col)) (t : ℝ) (ht : t = 1 ∨ t = -1) :
    0 ≤ t * (upDest p O t 3 0 - p 0) ∧ t * (upDest p O t 3 0 - p 0) < 5 / 4 := by
  have ht2 : t * t = 1 := sq_sigma ht
  obtain ⟨hα0, hα1⟩ := al_angle p O (-t)
  have hc := al_cos p O (-t)
  have hsn : 0 ≤ Real.sin (upAngle p O (-t)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hα0 (by linarith [Real.pi_pos])
  have hc2 : (0.8525 : ℝ) ≤ Real.cos (upAngle p O (-t)) ^ 2 := by
    have h2 : Real.cos (Real.pi / 4) ≤ Real.cos (2 * upAngle p O (-t)) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos])
    rw [Real.cos_pi_div_four] at h2
    have h3 : (1.41 : ℝ) ≤ Real.sqrt 2 := (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
    rw [Real.cos_sq]
    linarith
  have hsc := Real.sin_sq_add_cos_sq (upAngle p O (-t))
  have h12 : 12 * Real.sin (upAngle p O (-t)) < 5 * Real.cos (upAngle p O (-t)) := by
    by_contra hh
    have hh' := not_lt.1 hh
    have hm := mul_nonneg (sub_nonneg.2 hh')
      (show 0 ≤ 12 * Real.sin (upAngle p O (-t)) + 5 * Real.cos (upAngle p O (-t)) by linarith)
    nlinarith only [hm, hsc, hc2]
  rcases al_up0 p O t with h | h
  · rw [h, sub_self, mul_zero]
    constructor <;> norm_num
  · rw [h]
    have e : t * (p 0 + t * (3 / Real.cos (upAngle p O (-t))) * Real.sin (upAngle p O (-t)) - p 0)
        = 3 * Real.sin (upAngle p O (-t)) / Real.cos (upAngle p O (-t)) := by
      linear_combination (3 * Real.sin (upAngle p O (-t)) / Real.cos (upAngle p O (-t))) * ht2
    rw [e]
    refine ⟨div_nonneg (by linarith) hc.le, ?_⟩
    rw [div_lt_iff₀ hc]
    linarith

/-- The angle of the upward move is at most the depression of a point `v` that is at least as
depressed as some robot of `awayLowS`. -/
theorem al_tan (p : P) (O : Finset (P × Col)) (κ : ℝ) (v : P) (hv1 : v 1 ≤ p 1) (hv0 : v 0 ≠ p 0)
    (w : P × Col) (hw : w ∈ awayLowS p O κ)
    (hr : (v 1 - p 1) / dist v p ≤ (w.1 1 - p 1) / dist w.1 p) :
    Real.sin (upAngle p O κ) * |v 0 - p 0| ≤ Real.cos (upAngle p O κ) * (p 1 - v 1) := by
  have hn : (awayLowS p O κ).Nonempty := ⟨w, hw⟩
  obtain ⟨S, hS⟩ : ∃ S, S = (awayLowS p O κ).sup' hn (fun x => (x.1 1 - p 1) / dist x.1 p) :=
    ⟨_, rfl⟩
  have hang : upAngle p O κ = Real.arccos (Real.sqrt (1 - S ^ 2)) / 4 := by
    unfold upAngle
    rw [dite_eq_left hn, hS]
  have hS0 : S ≤ 0 := by
    rw [hS]
    refine Finset.sup'_le _ _ fun x hx => ?_
    have := (Finset.mem_filter.1 hx).2
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) dist_nonneg
  have hvS : (v 1 - p 1) / dist v p ≤ S := by
    refine hr.trans ?_
    rw [hS]
    exact Finset.le_sup' (fun x : P × Col => (x.1 1 - p 1) / dist x.1 p) hw
  have hD0 : 0 < dist v p := dist_pos.2 fun h => hv0 (by rw [h])
  have hDsq := pc_dist_sq v p
  obtain ⟨D, hD⟩ : ∃ D, D = dist v p := ⟨_, rfl⟩
  rw [← hD] at hvS hD0 hDsq
  obtain ⟨A, hAdef⟩ : ∃ A, A = |v 0 - p 0| / D := ⟨_, rfl⟩
  obtain ⟨B, hBdef⟩ : ∃ B, B = (p 1 - v 1) / D := ⟨_, rfl⟩
  have hAD : A * D = |v 0 - p 0| := by rw [hAdef]; exact div_mul_cancel₀ _ hD0.ne'
  have hBD : B * D = p 1 - v 1 := by rw [hBdef]; exact div_mul_cancel₀ _ hD0.ne'
  have hA0 : 0 ≤ A := by rw [hAdef]; exact div_nonneg (abs_nonneg _) hD0.le
  have hB0 : 0 ≤ B := by rw [hBdef]; exact div_nonneg (by linarith) hD0.le
  have hAB : A ^ 2 + B ^ 2 = 1 := by
    have h2 : (A * D) ^ 2 + (B * D) ^ 2 = D ^ 2 := by
      rw [hAD, hBD, hDsq, sq_abs]; ring
    have h3 : (A ^ 2 + B ^ 2 - 1) * D ^ 2 = 0 := by linear_combination h2
    have h4 := (mul_eq_zero.1 h3).resolve_right (pow_ne_zero 2 hD0.ne')
    linarith
  have hSB : -S ≤ B := by
    have : (v 1 - p 1) / D = -B := by rw [hBdef]; ring
    rw [this] at hvS
    linarith
  have hS2 : S ^ 2 ≤ B ^ 2 := by
    have := mul_self_le_mul_self (neg_nonneg.2 hS0) hSB
    nlinarith only [this]
  have hS1 : 0 ≤ 1 - S ^ 2 := by nlinarith only [hS2, hAB, sq_nonneg A]
  have hq1 : Real.sqrt (1 - S ^ 2) ≤ 1 :=
    Real.sqrt_le_iff.2 ⟨zero_le_one, by nlinarith only [sq_nonneg S]⟩
  have hq0 := Real.sqrt_nonneg (1 - S ^ 2)
  have hb0 := Real.arccos_nonneg (Real.sqrt (1 - S ^ 2))
  have hb1 := Real.arccos_le_pi_div_two.2 hq0
  have hpi := Real.pi_pos
  have hsin : Real.sin (upAngle p O κ) ≤ B := by
    have h1 : Real.sin (Real.arccos (Real.sqrt (1 - S ^ 2)) / 4) ≤
        Real.sin (Real.arccos (Real.sqrt (1 - S ^ 2))) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hb1 (by linarith)
    rw [Real.sin_arccos, Real.sq_sqrt hS1, sub_sub_cancel, Real.sqrt_sq_eq_abs,
      abs_of_nonpos hS0] at h1
    rw [hang]
    exact h1.trans hSB
  have hcos : A ≤ Real.cos (upAngle p O κ) := by
    have h1 : Real.cos (Real.arccos (Real.sqrt (1 - S ^ 2))) ≤
        Real.cos (Real.arccos (Real.sqrt (1 - S ^ 2)) / 4) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
    rw [Real.cos_arccos (by linarith) hq1] at h1
    rw [hang]
    refine le_trans ?_ h1
    exact (le_abs_self A).trans (Real.abs_le_sqrt (by linarith))
  have k1 := mul_le_mul_of_nonneg_right hsin (abs_nonneg (v 0 - p 0))
  have k2 := mul_le_mul_of_nonneg_right hcos (by linarith : 0 ≤ p 1 - v 1)
  have k3 : B * |v 0 - p 0| = A * (p 1 - v 1) := by rw [← hAD, ← hBD]; ring
  linarith

/-- **The upward move turns away from every robot at or below the line** that is on the other side
of the lean, or at least as depressed as a seen robot of the leaning side. -/
theorem al_dot (p : P) (O : Finset (P × Col)) (T : ℝ) (hT : T = 1 ∨ T = -1) (v : P)
    (hv1 : v 1 ≤ p 1)
    (hcase : 0 < T * (v 0 - p 0) → ∃ w ∈ awayLowS p O (-T),
      (v 1 - p 1) / dist v p ≤ (w.1 1 - p 1) / dist w.1 p) :
    (upDest p O T 3 0 - p 0) * (v 0 - p 0) + (upDest p O T 3 1 - p 1) * (v 1 - p 1) ≤ 0 := by
  have hT2 := sq_sigma hT
  rw [al_up1]
  by_cases ha : 0 < T * (v 0 - p 0)
  · rcases al_up0 p O T with h | h
    · rw [h]
      linarith
    · obtain ⟨w, hw, hr⟩ := hcase ha
      have hv0 : v 0 ≠ p 0 := by
        intro h'
        rw [h', sub_self, mul_zero] at ha
        exact lt_irrefl _ ha
      have hk := al_tan p O (-T) v hv1 hv0 w hw hr
      have hc := al_cos p O (-T)
      rw [al_abs hT ha] at hk
      rw [h]
      generalize Real.cos (upAngle p O (-T)) = c at hk hc ⊢
      generalize Real.sin (upAngle p O (-T)) = s at hk ⊢
      have hcc : 3 / c * c = 3 := div_mul_cancel₀ _ hc.ne'
      have he : (p 0 + T * (3 / c) * s - p 0) * (v 0 - p 0) + (p 1 + 3 - p 1) * (v 1 - p 1) =
          3 / c * (s * (T * (v 0 - p 0)) - c * (p 1 - v 1)) := by
        linear_combination (p 1 - v 1) * hcc
      rw [he]
      exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg (by norm_num) hc.le) (by linarith)
  · have k := mul_nonneg (al_up p O T hT).1 (neg_nonneg.2 (not_lt.1 ha))
    have k2 : (upDest p O T 3 0 - p 0) * (v 0 - p 0) =
        T * (upDest p O T 3 0 - p 0) * (T * (v 0 - p 0)) := by
      linear_combination (-((upDest p O T 3 0 - p 0) * (v 0 - p 0))) * hT2
    rw [k2]
    linarith

/-! ## Rule level -/

/-- Sources of the aligning and dodging colours. -/
theorem al_src (p : P) (col : Col) (O : Finset (P × Col)) (h : (bRule p col O).1 ∈ dodgeFam) :
    col = cOff ∨ col = cMid ∨ (col = cAlign1 ∨ col = cAlign1o) ∨ col = cMv1 ∨ col = cMv2 ∨
      col = cMv3 :=
  MobilityMatters.Survey.MutualVisibility.Shared.DupDgSrc.dup_src p col O h

theorem al_bOff (p : P) (col : Col) (O : Finset (P × Col)) (hcol : col = cOff ∨ col = cMid) :
    bRule p col O = offRule p col O := by
  unfold bRule
  rw [ite_eq_left hcol]

theorem al_select (p : P) (col : Col) (O : Finset (P × Col)) (hc : col = cOff ∨ col = cMid) :
    (selectRule p col O).1 ∉ dodgeFam := by
  rcases hc with rfl | rfl <;> unfold selectRule markCol <;> split_ifs <;> (dsimp only; decide)

/-- The outputs of an `off`/`mid` robot. -/
theorem al_off_out (p : P) (col : Col) (O : Finset (P × Col)) (hc : col = cOff ∨ col = cMid) :
    (bRule p col O).1 ∈ ({cOff, cMid, cAlign1, cMv1, cAlign1o} : Finset Col) ∪ candFam ∪ pivFam := by
  rw [al_bOff p col O hc]
  rcases hc with rfl | rfl <;> unfold offRule interRule selectRule markCol <;> split_ifs <;>
    (dsimp only; decide)

/-- An `off`/`mid` robot starting to align or dodge. -/
theorem al_off (p : P) (col : Col) (O : Finset (P × Col)) (hcol : col = cOff ∨ col = cMid)
    (h : (bRule p col O).1 ∈ dodgeFam) :
    TwoPiv O ∧ p 1 < pY O ∧ p 1 = secY O ∧
      ((DodgeSel p O ∧ bRule p col O = (cMv1, upDest' p O (sgn (p 0 - cx O)) 3)) ∨
        (AlignSel p O ∧ FreeS O (alignSide p O) ∧
          (bRule p col O = (cAlign1, upDest p O (alignSide p O) 3) ∨
            bRule p col O = (cAlign1o, upDest p O (alignSide p O) 3)))) := by
  have hn : col ∉ dodgeFam := by
    rcases hcol with h' | h' <;> rw [h'] <;> decide
  rw [al_bOff p col O hcol] at h ⊢
  unfold offRule at h ⊢
  by_cases h1 : TwoPiv O ∧ p 1 < pY O
  · rw [ite_eq_left h1] at h ⊢
    refine ⟨h1.1, h1.2, ?_⟩
    unfold interRule at h ⊢
    by_cases h2 : p 1 = secY O
    · refine ⟨h2, ?_⟩
      rw [ite_eq_right (not_not.2 h2)] at h ⊢
      by_cases h3 : BothPivot O
      · rw [ite_eq_left h3] at h ⊢
        by_cases h4 : DodgeSel p O
        · rw [ite_eq_left h4]; exact Or.inl ⟨h4, rfl⟩
        · rw [ite_eq_right h4] at h; exact absurd h hn
      · rw [ite_eq_right h3] at h ⊢
        by_cases h4 : AlignSel p O ∧ FreeS O (alignSide p O)
        · rw [if_pos h4]
          refine Or.inr ⟨h4.1, h4.2, ?_⟩
          split_ifs
          · exact Or.inr rfl
          · exact Or.inl rfl
        · rw [if_neg h4] at h; exact absurd h hn
    · rw [ite_eq_left h2] at h; exact absurd h hn
  · rw [ite_eq_right h1] at h
    exact absurd h (al_select p col O hcol)

open Classical in
theorem al_al1 (p : P) (c : Col) (hc : c = cAlign1 ∨ c = cAlign1o) (O : Finset (P × Col)) :
    (TwoPiv O ∧ bRule p c O = (cAlign2, !₂[(pivX O (alignTgt p c O) + cx O) / 2, p 1])) ∨
      bRule p c O = (c, p) :=
  MobilityMatters.Survey.MutualVisibility.Shared.DupDgSrc.dup_al1 p c hc O

theorem al_mv1 (p : P) (O : Finset (P × Col)) :
    (TwoPiv O ∧ bRule p cMv1 O = (cMv2, !₂[cx O + 3 * sgn (p 0 - cx O), pY O + 1])) ∨
      bRule p cMv1 O = (cMv1, p) :=
  MobilityMatters.Survey.MutualVisibility.Shared.DupDgSrc.dup_mv1 p O

theorem al_mv2 (p : P) (O : Finset (P × Col)) :
    (TwoPiv O ∧ bRule p cMv2 O =
      (cMv3, !₂[(arcX O (sgn (p 0 - cx O)) (h3Y O (sgn (p 0 - cx O))) + cx O) / 2,
        h3Y O (sgn (p 0 - cx O))])) ∨
      bRule p cMv2 O = (cMv2, p) :=
  MobilityMatters.Survey.MutualVisibility.Shared.DupDgSrc.dup_mv2 p O

theorem al_mv3 (p : P) (O : Finset (P × Col)) :
    (TwoPiv O ∧ bRule p cMv3 O =
      (cMv4, !₂[arcX O (sgn (p 0 - cx O)) (topY O (sgn (p 0 - cx O)) + 3),
        topY O (sgn (p 0 - cx O)) + 3])) ∨
      bRule p cMv3 O = (cMv3, p) :=
  MobilityMatters.Survey.MutualVisibility.Shared.DupDgSrc.dup_mv3 p O

theorem al_mv4 (p : P) (O : Finset (P × Col)) : bRule p cMv4 O = (cVertex, p) := by
  simp (config := {decide := true}) only [bRule, mvRule, ite_true, ite_false]

theorem al_emove (p : P) (O : Finset (P × Col)) : bRule p cEmove O = (cVertex, p) := by
  simp (config := {decide := true}) only [bRule, ite_true, ite_false]

theorem al_vertex (p : P) (O : Finset (P × Col)) : (bRule p cVertex O).2 1 = p 1 := by
  simp (config := {decide := true}) only [bRule, ite_true, ite_false]
  unfold vertexRule
  split_ifs
  · exact al_v1 _ _
  · rfl

theorem al_topY (O : Finset (P × Col)) (s : ℝ) : pY O ≤ topY O s := by
  unfold topY
  split_ifs with hn
  · exact le_max_left _ _
  · exact le_rfl

theorem al_shift {σ T x u : ℝ} (hσ : σ = 1 ∨ σ = -1) (hT : T = 1 ∨ T = -1)
    (h0 : 0 ≤ T * (u - σ * x)) (h1 : T * (u - σ * x) < 5 / 4) : |σ * u - x| ≤ 5 / 4 := by
  rcases hσ with rfl | rfl <;> rcases hT with rfl | rfl <;>
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-! ## Run level: steps (local copies of the lemmas of `PhaseCertArrDodge`) -/

theorem dg_rstep {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (s : ℕ) (l : Fin k) :
    (r.posAt (s + 1) l = r.posAt s l ∧ colAt r (s + 1) l = colAt r s l ∧
        (r.state (s + 1)).phase l = (r.state s).phase l) ∨
    (r.ev s = .look l ∧ (r.state s).phase l = .idle ∧ r.posAt (s + 1) l = r.posAt s l ∧
        colAt r (s + 1) l = colAt r s l ∧
        (r.state (s + 1)).phase l = .looked (r.adv s) (r.state s).seen) ∨
    (r.ev s = .compute l ∧ ∃ (a : PlaneAdv k) (cf : Fin k → P × Col),
        (r.state s).phase l = .looked a cf ∧
        r.posAt (s + 1) l = r.posAt s l ∧ (cf l).1 = r.posAt s l ∧ (cf l).2 = colAt r s l ∧
        ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
          colAt r (s + 1) l = (gRule σ (cf l).1 (cf l).2 (gviewF cf l)).1 ∧
          (r.state (s + 1)).phase l = .moving (gRule σ (cf l).1 (cf l).2 (gviewF cf l)).2) ∨
    (∃ (y : P) (q : P), r.ev s = .progress l q ∧ (r.state s).phase l = .moving y ∧
        r.posAt (s + 1) l ∈ segment ℝ (r.posAt s l) y ∧ colAt r (s + 1) l = colAt r s l ∧
        (r.state (s + 1)).phase l = .moving y) ∨
    (∃ y : P, r.ev s = .arrive l ∧ (r.state s).phase l = .moving y ∧ r.posAt (s + 1) l = y ∧
        colAt r (s + 1) l = colAt r s l ∧ (r.state (s + 1)).phase l = .idle) :=
  MobilityMatters.Survey.MutualVisibility.Shared.DupDgRstep.dup_rstep inst r d hadm s l

end

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PrefreeGeo
