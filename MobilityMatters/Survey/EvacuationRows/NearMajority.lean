module

public import MobilityMatters.Techniques.LinePlan.Motions

@[expose] public section

/-!
# Evacuation on the line, three robots, one crash fault: ratio `7.438` (12 Nov 2026)

[Czyzowicz2021NearMajority] Theorem 3.2, `proof/near-majority-line-crash.md`.

**Part A (this section): waypoint paths.**  A scalar motion through the waypoints `P n` at the
times `T n` (`T 0 = 0`, strictly increasing, unbounded), at most unit speed between them, by
linear interpolation: `wpos`.  On a leg it is the interpolation (`wpos_on`), it starts at
`P 0`, and it is 1-Lipschitz (`wpos_lip`).
-/

namespace MobilityMatters.Survey.EvacuationRows.NearMajority

open MobilityMatters.Search
open MobilityMatters.Assemble.Search
open MobilityMatters.Formalization
open MobilityMatters.Survey.EvacuationRows.LinePlan

/-! ## A. Waypoint paths -/

/-- Waypoints and their times. -/
structure Waypoints where
  P : ℕ → ℝ
  T : ℕ → ℝ
  T0 : T 0 = 0
  mono : ∀ n, T n < T (n + 1)
  slow : ∀ n, |P (n + 1) - P n| ≤ T (n + 1) - T n
  unbounded : ∀ t : ℝ, ∃ n, t < T n

namespace Waypoints

variable (W : Waypoints)

/-- The waypoint times are monotone: `m ≤ n` gives `T m ≤ T n` (induction on `n` from the strict step `mono`). -/
theorem T_le {m n : ℕ} (h : m ≤ n) : W.T m ≤ W.T n := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => exact ih.trans (W.mono n).le

/-- Every waypoint time is nonnegative, since `T 0 = 0` and `T` is monotone. -/
theorem T_nonneg (n : ℕ) : 0 ≤ W.T n := by
  have := W.T_le (Nat.zero_le n); rw [W.T0] at this; exact this

/-- For every time `t` some leg `n` ends after `t`, i.e. `t < T (n + 1)`; this follows from `unbounded` and monotonicity, and makes `leg` well defined. -/
theorem exists_leg (t : ℝ) : ∃ n, t < W.T (n + 1) := by
  obtain ⟨n, hn⟩ := W.unbounded t
  exact ⟨n, hn.trans_le (W.T_le (Nat.le_succ n))⟩

open Classical in
/-- The leg containing the time `t`. -/
noncomputable def leg (t : ℝ) : ℕ := Nat.find (W.exists_leg t)

/-- The leg `leg t` ends strictly after `t`: `t < T (leg t + 1)`. -/
theorem leg_lt (t : ℝ) : t < W.T (W.leg t + 1) := Nat.find_spec (W.exists_leg t)

/-- For `t ≥ 0`, the leg `leg t` has started by `t`: `T (leg t) ≤ t` (by minimality of `leg t`, or `T 0 = 0` when the leg is `0`). -/
theorem leg_ge {t : ℝ} (ht : 0 ≤ t) : W.T (W.leg t) ≤ t := by
  by_cases h0 : W.leg t = 0
  · rw [h0, W.T0]; exact ht
  · have hpred : W.leg t - 1 < W.leg t := by omega
    have := Nat.find_min (W.exists_leg t) hpred
    rw [show W.leg t - 1 + 1 = W.leg t by omega] at this
    exact le_of_not_gt this

/-- Characterisation of `leg`: if `T n ≤ t < T (n + 1)` then `leg t = n`. -/
theorem leg_eq {t : ℝ} {n : ℕ} (h1 : W.T n ≤ t) (h2 : t < W.T (n + 1)) : W.leg t = n := by
  have ht : 0 ≤ t := (W.T_nonneg n).trans h1
  have hs := W.leg_lt t
  have hg := W.leg_ge ht
  rcases Nat.lt_trichotomy (W.leg t) n with h | h | h
  · have := W.T_le (Nat.succ_le_of_lt h); linarith
  · exact h
  · have := W.T_le (Nat.succ_le_of_lt h); linarith

/-- The velocity on the leg `n`. -/
noncomputable def vel (n : ℕ) : ℝ := (W.P (n + 1) - W.P n) / (W.T (n + 1) - W.T n)

/-- Each leg velocity has absolute value at most `1`, by the `slow` hypothesis of the waypoints. -/
theorem vel_le (n : ℕ) : |W.vel n| ≤ 1 := by
  unfold vel
  have hd : 0 < W.T (n + 1) - W.T n := by linarith [W.mono n]
  rw [abs_div, abs_of_pos hd, div_le_one hd]
  exact W.slow n

/-- The velocity times the duration of the leg `n` is its displacement: `vel n * (T (n+1) - T n) = P (n+1) - P n`. -/
theorem vel_mul (n : ℕ) : W.vel n * (W.T (n + 1) - W.T n) = W.P (n + 1) - W.P n := by
  unfold vel
  have hd : W.T (n + 1) - W.T n ≠ 0 := by linarith [W.mono n]
  field_simp

/-- **The position** at the time `t`. -/
noncomputable def wpos (t : ℝ) : ℝ :=
  if t ≤ 0 then W.P 0 else W.P (W.leg t) + W.vel (W.leg t) * (t - W.T (W.leg t))

/-- **On a leg, the position is the interpolation** (both ends included). -/
theorem wpos_on {n : ℕ} {t : ℝ} (h1 : W.T n ≤ t) (h2 : t ≤ W.T (n + 1)) :
    W.wpos t = W.P n + W.vel n * (t - W.T n) := by
  unfold wpos
  rcases eq_or_lt_of_le h2 with h2 | h2
  · -- the right end: the next leg starts there
    subst h2
    have hpos : 0 < W.T (n + 1) := (W.T_nonneg n).trans_lt (W.mono n)
    rw [if_neg (not_le.mpr hpos), W.leg_eq le_rfl (W.mono (n + 1)), sub_self, mul_zero, add_zero,
      W.vel_mul]
    ring
  · by_cases ht : t ≤ 0
    · rw [if_pos ht]
      have h0 : t = 0 := le_antisymm ht ((W.T_nonneg n).trans h1)
      have hn : W.T n = 0 := le_antisymm (h0 ▸ h1) (W.T_nonneg n)
      have : n = 0 := by
        by_contra hne
        have := W.T_le (Nat.one_le_iff_ne_zero.2 hne)
        have := W.mono 0
        rw [W.T0] at *
        linarith
      subst this; rw [h0, hn]; ring
    · rw [if_neg ht, W.leg_eq h1 h2]

/-- At a waypoint time `T n` the position is the waypoint `P n`. -/
theorem wpos_T (n : ℕ) : W.wpos (W.T n) = W.P n := by
  rw [W.wpos_on le_rfl (W.mono n).le]; ring

/-- At time `0` the position is `P 0`. -/
theorem wpos_zero : W.wpos 0 = W.P 0 := by
  have := W.wpos_T 0; rwa [W.T0] at this

/-- **The waypoint motion has speed at most `1`.** -/
theorem wpos_lip : Lip1 W.wpos := by
  have key : ∀ n, ∀ s t, 0 ≤ s → s ≤ t → t ≤ W.T n → |W.wpos t - W.wpos s| ≤ t - s := by
    intro n
    induction n with
    | zero =>
      intro s t hs hst ht
      rw [W.T0] at ht
      have h1 : t = 0 := le_antisymm ht (hs.trans hst)
      have h2 : s = 0 := le_antisymm (hst.trans ht) hs
      subst h1; subst h2; simp
    | succ n ih =>
      intro s t hs hst ht
      by_cases htn : t ≤ W.T n
      · exact ih s t hs hst htn
      · push Not at htn
        have hon : ∀ u, W.T n ≤ u → u ≤ W.T (n + 1) → W.wpos u = W.P n + W.vel n * (u - W.T n) :=
          fun u h1 h2 => W.wpos_on h1 h2
        have hv := W.vel_le n
        by_cases hsn : W.T n ≤ s
        · rw [hon t htn.le ht, hon s hsn (hst.trans ht)]
          rw [show W.P n + W.vel n * (t - W.T n) - (W.P n + W.vel n * (s - W.T n)) =
            W.vel n * (t - s) by ring, abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ t - s)]
          nlinarith [abs_nonneg (W.vel n)]
        · push Not at hsn
          have h1 := ih s (W.T n) hs hsn.le le_rfl
          have h2 : |W.wpos t - W.wpos (W.T n)| ≤ t - W.T n := by
            rw [hon t htn.le ht, hon (W.T n) le_rfl (W.mono n).le]
            rw [show W.P n + W.vel n * (t - W.T n) - (W.P n + W.vel n * (W.T n - W.T n)) =
              W.vel n * (t - W.T n) by ring, abs_mul,
              abs_of_nonneg (by linarith : (0:ℝ) ≤ t - W.T n)]
            nlinarith [abs_nonneg (W.vel n)]
          calc |W.wpos t - W.wpos s| ≤ |W.wpos t - W.wpos (W.T n)| + |W.wpos (W.T n) - W.wpos s| :=
                abs_sub_le _ _ _
            _ ≤ (t - W.T n) + (W.T n - s) := add_le_add h2 h1
            _ = t - s := by ring
  intro s t hs hst
  obtain ⟨n, hn⟩ := W.unbounded t
  exact key n s t hs hst hn.le

end Waypoints

/-! ## B. The schedule of Theorem 3.2 -/

/-- `ρ = r^{1/3}`. -/
noncomputable def ρ : ℝ := 93 / 49
/-- The first sub-turning point is `−a` times the turning point. -/
noncomputable def aP : ℝ := 17 / 10
/-- `q`, by (3.18) of the source (exactly). -/
noncomputable def qP : ℝ := 7220027 / 4754200
/-- `r = ρ³`. -/
noncomputable def rP : ℝ := ρ ^ 3
/-- `s = q(r − 1) − r`. -/
noncomputable def sP : ℝ := qP * (rP - 1) - rP

/-- The three points of a stage, as multiples of the turning point `e_h = (−ρ)^h`. -/
noncomputable def Cf : ℕ → ℝ
  | 0 => 1
  | 1 => -aP
  | _ => sP - aP

/-- Their times, as multiples of `ρ^h`. -/
noncomputable def TTf : ℕ → ℝ
  | 0 => 2 * qP - 1
  | 1 => 2 * qP + aP
  | _ => 2 * qP + aP + sP

/-- The time at the end of the leg leaving point `ℓ`, as a multiple of `ρ^h`. -/
noncomputable def TEf : ℕ → ℝ
  | 0 => 2 * qP + aP
  | 1 => 2 * qP + aP + sP
  | _ => (2 * qP - 1) * rP

/-- The direction of the leg leaving point `ℓ`, relative to the sign of `e_h`. -/
def δf : ℕ → ℝ
  | 0 => -1
  | 1 => 1
  | _ => -1

/-- `ρ = 93/49` is positive. -/
theorem ρ_pos : 0 < ρ := by unfold ρ; norm_num
/-- `ρ = 93/49` is greater than `1`. -/
theorem ρ_gt : 1 < ρ := by unfold ρ; norm_num
/-- `r = ρ³` as an explicit rational: `804357/117649`. -/
theorem rP_eq : rP = 804357 / 117649 := by unfold rP ρ; norm_num
/-- The definition of `s`, restated: `s = q (r - 1) - r`. -/
theorem sP_eq : sP = qP * (rP - 1) - rP := rfl
/-- `s` with `q` kept and `r` replaced by its explicit rational value. -/
theorem sP_val : sP = 7220027 / 4754200 * (804357 / 117649 - 1) - 804357 / 117649 := by
  rw [sP_eq, rP_eq]; rfl
/-- `s` is positive (numerical check on the explicit rationals). -/
theorem sP_pos : 0 < sP := by rw [sP_val]; norm_num
/-- The first stage time satisfies `1 ≤ 2q - 1` (numerical check on `q`). -/
theorem TT0_ge : 1 ≤ 2 * qP - 1 := by unfold qP; norm_num
/-- The leg from the last point of a stage to the next turning point is at unit speed. -/
theorem leg2_len : (2 * qP - 1) * rP - (2 * qP + aP + sP) = rP + sP - aP := by
  rw [sP_eq]; ring
/-- The length `r + s - a` of the last leg of a stage is positive (numerical check). -/
theorem leg2_pos : 0 < rP + sP - aP := by rw [sP_val, rP_eq]; unfold aP; norm_num

/-- The first stage of robot `i`: the scales below `ρ^{−9}` are never read. -/
def base (i : Fin 3) : ℤ := -9 + i

/-- The stage of the waypoint `k + 1`. -/
def stg (i : Fin 3) (k : ℕ) : ℤ := base i + 3 * (k / 3 : ℕ)

/-- **The waypoints of robot `i`**: the origin at the time `0`, then the three points of each
of its stages. -/
noncomputable def wayP (i : Fin 3) : ℕ → ℝ
  | 0 => 0
  | k + 1 => Cf (k % 3) * (-ρ) ^ stg i k

/-- The waypoint times of robot `i`: time `0` at the origin, then `TTf (k % 3) * ρ ^ stg i k` for the waypoint `k + 1`. -/
noncomputable def wayT (i : Fin 3) : ℕ → ℝ
  | 0 => 0
  | k + 1 => TTf (k % 3) * ρ ^ stg i k

/-- The absolute value of `(-ρ)^h` is `ρ^h`, for an integer exponent `h`. -/
theorem negρ_zpow_abs (h : ℤ) : |(-ρ) ^ h| = ρ ^ h := by
  rw [abs_zpow, abs_neg, abs_of_pos ρ_pos]

/-- `ρ^h` is positive for every integer `h`. -/
theorem ρ_zpow_pos (h : ℤ) : 0 < ρ ^ h := zpow_pos ρ_pos h

/-- Shifting a stage by three multiplies the turning point by `-r`: `(-ρ)^(h+3) = -r * (-ρ)^h`. -/
theorem negρ_zpow_add3 (h : ℤ) : (-ρ) ^ (h + 3) = -rP * (-ρ) ^ h := by
  rw [zpow_add₀ (by have := ρ_pos; intro h; linarith), rP]; norm_num; ring

/-- Shifting a stage by three multiplies the time scale by `r`: `ρ^(h+3) = r * ρ^h`. -/
theorem ρ_zpow_add3 (h : ℤ) : ρ ^ (h + 3) = rP * ρ ^ h := by
  rw [zpow_add₀ ρ_pos.ne', rP]; norm_num; ring

/-- The successor waypoint: within the stage, or the first point of the next stage. -/
theorem stg_succ (i : Fin 3) (k : ℕ) :
    (k % 3 < 2 ∧ (k + 1) % 3 = k % 3 + 1 ∧ stg i (k + 1) = stg i k) ∨
    (k % 3 = 2 ∧ (k + 1) % 3 = 0 ∧ stg i (k + 1) = stg i k + 3) := by
  unfold stg
  by_cases h : k % 3 = 2
  · right
    refine ⟨h, by omega, ?_⟩
    have : (k + 1) / 3 = k / 3 + 1 := by omega
    rw [this]; push_cast; ring
  · left
    refine ⟨by omega, by omega, ?_⟩
    have : (k + 1) / 3 = k / 3 := by omega
    rw [this]

/-- **The waypoints of robot `i`.** -/
noncomputable def way (i : Fin 3) : Waypoints where
  P := wayP i
  T := wayT i
  T0 := rfl
  mono := by
    intro n
    cases n with
    | zero =>
      show (0 : ℝ) < TTf (0 % 3) * ρ ^ stg i 0
      have := ρ_zpow_pos (stg i 0); have := TT0_ge
      simp only [Nat.zero_mod, TTf]; nlinarith
    | succ k =>
      show TTf (k % 3) * ρ ^ stg i k < TTf ((k + 1) % 3) * ρ ^ stg i (k + 1)
      have hp := ρ_zpow_pos (stg i k)
      have hs := sP_pos
      rcases stg_succ i k with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · rw [h2, h3]
        apply mul_lt_mul_of_pos_right _ hp
        interval_cases (k % 3) <;> simp only [TTf] <;> unfold aP <;> linarith
      · rw [h1, h2, h3, ρ_zpow_add3]
        simp only [TTf]
        have := leg2_len; have := leg2_pos
        nlinarith
  slow := by
    intro n
    cases n with
    | zero =>
      show |Cf (0 % 3) * (-ρ) ^ stg i 0 - 0| ≤ TTf (0 % 3) * ρ ^ stg i 0 - 0
      simp only [Nat.zero_mod, Cf, TTf, one_mul, sub_zero, negρ_zpow_abs]
      have := ρ_zpow_pos (stg i 0); have := TT0_ge; nlinarith
    | succ k =>
      show |Cf ((k + 1) % 3) * (-ρ) ^ stg i (k + 1) - Cf (k % 3) * (-ρ) ^ stg i k| ≤
        TTf ((k + 1) % 3) * ρ ^ stg i (k + 1) - TTf (k % 3) * ρ ^ stg i k
      have hp := ρ_zpow_pos (stg i k)
      have habs := negρ_zpow_abs (stg i k)
      rcases stg_succ i k with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · rw [h2, h3, ← sub_mul, ← sub_mul, abs_mul, habs]
        apply le_of_eq
        congr 1
        interval_cases (k % 3) <;> simp only [Cf, TTf]
        · rw [show -aP - 1 = -(1 + aP) by ring, abs_neg, abs_of_pos (by unfold aP; norm_num)]; ring
        · rw [show sP - aP - -aP = sP by ring, abs_of_pos sP_pos]; ring
      · rw [h1, h2, h3, negρ_zpow_add3, ρ_zpow_add3]
        simp only [Cf, TTf]
        rw [show 1 * (-rP * (-ρ) ^ stg i k) - (sP - aP) * (-ρ) ^ stg i k =
          -(rP + sP - aP) * (-ρ) ^ stg i k by ring, abs_mul, abs_neg, habs,
          abs_of_pos leg2_pos]
        have := leg2_len
        nlinarith
  unbounded := by
    intro t
    -- the times of the turning points grow like `ρ^{3m}`
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (max t 0 / ((2 * qP - 1) * ρ ^ base i) + 1)
      (by unfold ρ; norm_num : (1 : ℝ) < ρ ^ 3)
    refine ⟨3 * m + 1, ?_⟩
    show t < TTf ((3 * m) % 3) * ρ ^ stg i (3 * m)
    have hst : stg i (3 * m) = base i + 3 * (m : ℤ) := by
      unfold stg; rw [show 3 * m / 3 = m by omega]
    rw [show (3 * m) % 3 = 0 by omega, hst, zpow_add₀ ρ_pos.ne']
    simp only [TTf]
    have hb := ρ_zpow_pos (base i)
    have hT := TT0_ge
    have hz : ρ ^ (3 * (m : ℤ)) = (ρ ^ 3) ^ m := by
      rw [show (3 * (m : ℤ)) = ((3 * m : ℕ) : ℤ) by push_cast; ring, zpow_natCast, pow_mul]
    rw [hz]
    have hpos : 0 < (2 * qP - 1) * ρ ^ base i := by nlinarith
    rw [div_add_one hpos.ne', div_lt_iff₀ hpos] at hm
    have := le_max_left t 0
    nlinarith

/-- The robot whose stages contain `h`. -/
def owner (h : ℤ) : Fin 3 := ⟨(h % 3).toNat, by omega⟩

/-- For `h ≥ -7`, the stage `h` is one of the stages of its owner: some `m : ℕ` has `base (owner h) + 3 m = h`. -/
theorem owner_stage (h : ℤ) (hh : -7 ≤ h) : ∃ m : ℕ, base (owner h) + 3 * (m : ℤ) = h := by
  refine ⟨((h + 9 - h % 3) / 3).toNat, ?_⟩
  simp only [base, owner]
  omega

/-- For `l < 3`, the waypoint `3m + l + 1` lies in the stage `base i + 3m` and has index `l` within its stage: `(3m + l) % 3 = l`. -/
theorem stg_of (i : Fin 3) (m l : ℕ) (hl : l < 3) :
    stg i (3 * m + l) = base i + 3 * (m : ℤ) ∧ (3 * m + l) % 3 = l := by
  unfold stg
  refine ⟨?_, by omega⟩
  rw [show (3 * m + l) / 3 = m by omega]

/-- The next waypoint after the point `ℓ` of a stage. -/
theorem way_next (i : Fin 3) (m l : ℕ) (hl : l < 3) :
    (way i).P (3 * m + l + 2) - (way i).P (3 * m + l + 1) =
        δf l * (TEf l - TTf l) * (-ρ) ^ (base i + 3 * (m : ℤ)) ∧
      (way i).T (3 * m + l + 2) = TEf l * ρ ^ (base i + 3 * (m : ℤ)) ∧
      (way i).T (3 * m + l + 1) = TTf l * ρ ^ (base i + 3 * (m : ℤ)) ∧
      (way i).P (3 * m + l + 1) = Cf l * (-ρ) ^ (base i + 3 * (m : ℤ)) := by
  obtain ⟨h1, h2⟩ := stg_of i m l hl
  have hP1 : (way i).P (3 * m + l + 1) = Cf l * (-ρ) ^ (base i + 3 * (m : ℤ)) := by
    show Cf ((3 * m + l) % 3) * (-ρ) ^ stg i (3 * m + l) = _; rw [h1, h2]
  have hT1 : (way i).T (3 * m + l + 1) = TTf l * ρ ^ (base i + 3 * (m : ℤ)) := by
    show TTf ((3 * m + l) % 3) * ρ ^ stg i (3 * m + l) = _; rw [h1, h2]
  refine ⟨?_, ?_, hT1, hP1⟩
  · rw [hP1]
    show Cf ((3 * m + l + 1) % 3) * (-ρ) ^ stg i (3 * m + l + 1) - _ = _
    rcases stg_succ i (3 * m + l) with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩
    · rw [a2, a3, h1, h2]
      rw [h2] at a1
      interval_cases l <;> simp only [Cf, TTf, TEf, δf] <;> ring
    · rw [a2, a3, h1, negρ_zpow_add3]
      rw [h2] at a1
      subst a1
      simp only [Cf, TTf, TEf, δf]
      have := leg2_len
      linear_combination ((-ρ) ^ (base i + 3 * (m : ℤ))) * this
  · show TTf ((3 * m + l + 1) % 3) * ρ ^ stg i (3 * m + l + 1) = _
    rcases stg_succ i (3 * m + l) with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩
    · rw [a2, a3, h1, h2]
      rw [h2] at a1
      interval_cases l <;> simp only [TTf, TEf]
    · rw [a2, a3, h1, ρ_zpow_add3]
      rw [h2] at a1
      subst a1
      simp only [TTf, TEf]; ring

/-- **The leg formula**: on the leg leaving its point `ℓ` of the stage `h`, the owner of `h` is
at `(−ρ)^h (C_ℓ + δ_ℓ (u − T_ℓ))` at the time `u ρ^h`. -/
theorem leg_formula (h : ℤ) (hh : -7 ≤ h) (l : ℕ) (hl : l < 3) (u : ℝ) (h1 : TTf l ≤ u)
    (h2 : u ≤ TEf l) :
    (way (owner h)).wpos (u * ρ ^ h) = (-ρ) ^ h * (Cf l + δf l * (u - TTf l)) := by
  obtain ⟨m, hm⟩ := owner_stage h hh
  obtain ⟨d1, d2, d3, d4⟩ := way_next (owner h) m l hl
  rw [hm] at d1 d2 d3 d4
  have hp := ρ_zpow_pos h
  have hlen : 0 < TEf l - TTf l := by
    interval_cases l <;> simp only [TTf, TEf]
    · unfold aP; norm_num
    · linarith [sP_pos]
    · have := leg2_len; have := leg2_pos; linarith
  rw [(way (owner h)).wpos_on (n := 3 * m + l + 1) (by rw [d3]; nlinarith)
    (by rw [show 3 * m + l + 1 + 1 = 3 * m + l + 2 by ring, d2]; nlinarith)]
  have hv := (way (owner h)).vel_mul (3 * m + l + 1)
  rw [show 3 * m + l + 1 + 1 = 3 * m + l + 2 by ring, d1, d2, d3] at hv
  -- the velocity times `ρ^h` is `δ (−ρ)^h`
  have hvel : (way (owner h)).vel (3 * m + l + 1) * ρ ^ h = δf l * (-ρ) ^ h := by
    have : ((way (owner h)).vel (3 * m + l + 1) * ρ ^ h - δf l * (-ρ) ^ h) * (TEf l - TTf l) = 0 := by
      linear_combination hv
    rcases mul_eq_zero.1 this with h0 | h0
    · linarith
    · linarith
  rw [d4, d3]
  linear_combination (u - TTf l) * hvel

/-! ## C. Windows -/

/-- Splits the sign from the size: `(-ρ)^n = (-1)^n * ρ^n` for an integer `n`. -/
theorem negρ_zpow_split (n : ℤ) : (-ρ) ^ n = (-1) ^ n * ρ ^ n := by
  rw [neg_eq_neg_one_mul, mul_zpow]

/-- **A robot on a leg, in the coordinates of the window `g`**: at the time `τ ρ^g` the owner
of the stage `g + gp` is at `(−ρ)^g (p₀ + dir (τ − t₀))`. -/
theorem on_leg (g gp : ℤ) (hg : -7 ≤ g + gp) (l : ℕ) (hl : l < 3) (τ t₀ t₁ p₀ dir : ℝ)
    (ht0 : TTf l * ρ ^ gp = t₀) (ht1 : TEf l * ρ ^ gp = t₁) (hp : Cf l * (-ρ) ^ gp = p₀)
    (hd : δf l * (-1) ^ gp = dir) (h1 : t₀ ≤ τ) (h2 : τ ≤ t₁) :
    (way (owner (g + gp))).wpos (τ * ρ ^ g) = (-ρ) ^ g * (p₀ + dir * (τ - t₀)) := by
  have hgp := ρ_zpow_pos gp
  have hg' := ρ_zpow_pos g
  have hsplit : ρ ^ (g + gp) = ρ ^ g * ρ ^ gp := zpow_add₀ ρ_pos.ne' g gp
  have key := leg_formula (g + gp) hg l hl (τ / ρ ^ gp)
    (by rw [le_div_iff₀ hgp]; linarith) (by rw [div_le_iff₀ hgp]; linarith)
  rw [show τ / ρ ^ gp * ρ ^ (g + gp) = τ * ρ ^ g by rw [hsplit]; field_simp] at key
  rw [key, zpow_add₀ (by have := ρ_pos; intro h; linarith), ← hp, ← hd, ← ht0,
    negρ_zpow_split gp]
  field_simp

/-- The relative robot `k` of the window `g`: the owner of the stage `g + k`. -/
def rel (g : ℤ) (k : Fin 3) : Fin 3 := owner (g + k)

/-- If `gp % 3 = k`, the owner of the stage `g + gp` is the relative robot `k` of the window `g`. -/
theorem owner_mod (g gp : ℤ) (k : Fin 3) (h : gp % 3 = k) : owner (g + gp) = rel g k := by
  unfold rel owner; ext; simp only; omega

/-- The relative robots of a window are distinct: `rel g` is injective on `Fin 3` (hence bijective). -/
theorem rel_injective (g : ℤ) : Function.Injective (rel g) := by
  intro k k' h
  unfold rel owner at h
  rw [Fin.mk.injEq] at h
  ext; omega

/-- The bound. -/
noncomputable def Rb : ℝ := 7438 / 1000

/-- **A good witness for the exit `x` and the faulty robot `f`** (or none): a robot that is not
faulty is at the exit at some time `τ ≥ 0`, and every robot that is not faulty, walking to the
exit from where it is at the time `τ`, arrives by `Rb |x|`. -/
def Good (x : ℝ) (f : Option (Fin 3)) : Prop :=
  ∃ j : Fin 3, f ≠ some j ∧ ∃ τ, 0 ≤ τ ∧ (way j).wpos τ = x ∧
    ∀ k : Fin 3, f ≠ some k → τ + |(way k).wpos τ - x| ≤ Rb * |x|

/-- **From a certificate to a good witness**, in the window `g`: the data of the legs of the
three relative robots, the time `τ = α + β λ`, and the affine facts. -/
theorem good_of_cert (g : ℤ) (hg : -5 ≤ g) (σ lam : ℝ) (hσ : σ = 1 ∨ σ = -1) (hlam : 0 < lam)
    (fr : Option (Fin 3)) (j : Fin 3) (hj : fr ≠ some j) (τ : ℝ) (hτ : 0 ≤ τ)
    (gp : Fin 3 → ℤ) (ll : Fin 3 → ℕ) (t0 t1 p0 dir : Fin 3 → ℝ)
    (hval : ∀ k, fr ≠ some k → ll k < 3 ∧ gp k % 3 = k ∧ -2 ≤ gp k ∧
      TTf (ll k) * ρ ^ gp k = t0 k ∧ TEf (ll k) * ρ ^ gp k = t1 k ∧
      Cf (ll k) * (-ρ) ^ gp k = p0 k ∧ δf (ll k) * (-1) ^ gp k = dir k)
    (hwin : ∀ k, fr ≠ some k → t0 k ≤ τ ∧ τ ≤ t1 k)
    (hbd : ∀ k, fr ≠ some k → |p0 k + dir k * (τ - t0 k) - σ * lam| ≤ Rb * lam - τ)
    (hwit : p0 j + dir j * (τ - t0 j) = σ * lam) :
    Good (σ * lam * (-ρ) ^ g) (fr.map (rel g)) := by
  have hg' := ρ_zpow_pos g
  have pos : ∀ k, fr ≠ some k → (way (rel g k)).wpos (τ * ρ ^ g) =
      (-ρ) ^ g * (p0 k + dir k * (τ - t0 k)) := by
    intro k hk
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hval k hk
    rw [← owner_mod g (gp k) k a2]
    exact on_leg g (gp k) (by omega) (ll k) a1 τ (t0 k) (t1 k) (p0 k) (dir k) a4 a5 a6 a7
      (hwin k hk).1 (hwin k hk).2
  have habs : |σ * lam * (-ρ) ^ g| = lam * ρ ^ g := by
    rw [abs_mul, abs_mul, negρ_zpow_abs, abs_of_pos hlam]
    rcases hσ with rfl | rfl <;> simp
  have hne : ∀ k, fr ≠ some k ↔ fr.map (rel g) ≠ some (rel g k) := by
    intro k
    constructor
    · intro h h'
      apply h
      cases fr with
      | none => simp at h'
      | some f => simp only [Option.map_some, Option.some.injEq] at h'; rw [rel_injective g h']
    · intro h h'; apply h; rw [h']; rfl
  have hsurj : ∀ k' : Fin 3, ∃ k, rel g k = k' :=
    (Finite.injective_iff_surjective.1 (rel_injective g))
  refine ⟨rel g j, (hne j).1 hj, τ * ρ ^ g, by positivity, ?_, ?_⟩
  · rw [pos j hj, hwit]; ring
  · intro k' hk'
    obtain ⟨k, rfl⟩ := hsurj k'
    have hk := (hne k).2 hk'
    rw [pos k hk, habs]
    rw [show (-ρ) ^ g * (p0 k + dir k * (τ - t0 k)) - σ * lam * (-ρ) ^ g =
      (-ρ) ^ g * (p0 k + dir k * (τ - t0 k) - σ * lam) by ring, abs_mul, negρ_zpow_abs]
    have := hbd k hk
    nlinarith

end MobilityMatters.Survey.EvacuationRows.NearMajority
