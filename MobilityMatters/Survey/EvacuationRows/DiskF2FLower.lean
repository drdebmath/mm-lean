module

public import MobilityMatters.Assemble.Search.ComposeFacts
public import MobilityMatters.Survey.EvacuationRows.DiskPairLower
public import MobilityMatters.Survey.Evacuation.Lemmas.DiskF2FRuns
public import MobilityMatters.Survey.Evacuation.Models.DiskManyF2f
public import MobilityMatters.Survey.Evacuation.Models.Assumptions.DiskManyF2f

@[expose] public section

/-!
# `k` face-to-face robots need `3 + 2π/k - 4π/k²` to evacuate the disk

[Czyzowicz2014Evacuating] Lemma 1 and Theorem 9 (`3 + 2π/k - O(k⁻²)`, face-to-face), in a
finite form with an explicit constant and no limit.  Let `F(p)` be the first time a robot is
at the exit `p` in the run of `p`, and `τ = 1 + (2π - 3π/k)/k`.

* **Case A** (`early_antipode`): an exit `p` first found at a time `F(p) < 3` gives
  `T ≥ F(p) + 2`.  In the run of the antipode `-p`, the finder `R` of `p` follows its run of
  `p` up to `F(p)`: by the light-cone lemma (`Cone.cone_lemma`) a robot that moves
  differently at the time `s` is within `s - F(-p) ≤ s - 1` of `-p`, and `R`, which is at `p`
  at the time `F(p)`, is within `F(p) - s` of `p`; so `2 ≤ F(p) - 1`.  Then `R` is at `p` at
  the time `F(p)`, at distance `2` from the exit.  With `τ ≤ F(p) < 3`, `T ≥ τ + 2`.
* **Case B**: every exit has `F < τ` (*early*) or `F ≥ 3` (*late*).  Two late exits `p, q`
  give `T ≥ 3 + |pq|` (`late_pair`: the finder of the earlier one is there in both runs).
  The early exits of a finite `d`-separated set are all reached, in the run of the one found
  last, by the time `τ`, so there are at most `k(τ - 1 + d)/d` of them (`early_count`,
  `counting_bound_points`).  On the grid of `M = 16k²` points anchored at a late exit `u`,
  either a late grid point is at angle at least `2π/k` from `u`, or the late grid points
  lie in the window of the indices `[-y, x]` around `u`, all others are early, and the
  count forces `x + y ≥ 16k = M/k`: the late points `Q x` and `Q (-y)` are at angle at least
  `2π/k`.  Either way `T ≥ 3 + 2 sin (π/k)`.

The run family `F2FRuns` with `early_antipode`, `late_pair`, `early_count`, the packing count
`counting_bound_points` and the chord lemmas are shared with the `disk_three_f2f` row and live in
`Survey/Evacuation/Lemmas/DiskF2FRuns.lean` (hub task 674); `main`, `deadline` and the row
statements are proved here.

`min (τ + 2, 3 + 2 sin(π/k)) ≥ 3 + 2π/k - 4π/k²` for `k ≥ 5`; for `k ≤ 4` the pair bound
`3 + π/k` (`DiskPairLower.all_lower`) suffices.

Rows: `obligation_lb_Czyzowicz2014Evacuating_disk_many_f2f_0` (fault-free),
`obligation_lb_Czyzowicz2014Evacuating_disk_crash_f2f_1` and
`obligation_lb_Czyzowicz2014Evacuating_disk_byzantine_f2f_1` (the instances whose faulty
index is outside the team), all with `C = 4π`.
-/

namespace MobilityMatters.Survey.EvacuationRows.DiskF2FLower

open MobilityMatters.Search
open MobilityMatters.Assemble.Search
open MobilityMatters.Assemble.Search.Compose
open MobilityMatters.Assemble.Search.Assumptions
open MobilityMatters.Formalization
open MobilityMatters.Survey.Evacuation
open MobilityMatters.Survey.EvacuationDisk
open MobilityMatters.Survey.EvacuationDisk.WirelessLower
open MobilityMatters.Survey.EvacuationRows.DiskFaultLower
open MobilityMatters.Survey.Evacuation.LemmasDiskF2FRuns

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "S1" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1

/-! ## The arithmetic -/

/-- **The count of the early grid points is too large** when the late window is shorter than
`16k`: with `M = 16k²` and `d = 2 sin (π/M)`, `(M - n - 1 - k) d > 2π - 3π/k`. -/
theorem count_contra {K n : ℝ} (hK : 5 ≤ K) (hn0 : 0 ≤ n) (hn : n < 16 * K) :
    2 * Real.pi - 3 * Real.pi / K <
      (16 * K ^ 2 - n - 1 - K) * (2 * Real.sin (Real.pi / (16 * K ^ 2))) := by
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_lt_four
  have hKpos : 0 < K := by linarith
  set M := 16 * K ^ 2 with hM
  have hMpos : 0 < M := by positivity
  have hM400 : 400 ≤ M := by nlinarith
  set x := Real.pi / M with hx
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ 1 := by rw [hx, div_le_one hMpos]; linarith
  have hsin : x - x ^ 3 / 4 < Real.sin x := by
    have := Real.sin_gt_sub_cube hx0; have : 0 < x ^ 3 := by positivity
    linarith
  set A := M - n - 1 - K with hA
  have hA0 : 16 * K ^ 2 - 17 * K - 1 < A := by rw [hA, hM]; linarith
  have hApos : 0 < A := by nlinarith
  have hAM : A ≤ M := by rw [hA]; linarith
  have hd : A * (2 * (x - x ^ 3 / 4)) ≤ A * (2 * Real.sin x) :=
    mul_le_mul_of_nonneg_left (by linarith) hApos.le
  -- `A (2x - x³/2) ≥ 2 A x - M x³/2`
  have hx3 : 0 ≤ x ^ 3 := by positivity
  have h1 : A * (2 * (x - x ^ 3 / 4)) ≥ 2 * A * x - M * x ^ 3 / 2 := by nlinarith
  -- `2 A x > 2(16K² - 17K - 1) π / M`
  have hMx : M * x = Real.pi := by rw [hx]; field_simp
  have h2 : 2 * A * x > 2 * (16 * K ^ 2 - 17 * K - 1) * x := by nlinarith
  -- `M x³ = π x²`, and `x ≤ π/400`
  have h3 : M * x ^ 3 = Real.pi * x ^ 2 := by rw [show M * x ^ 3 = (M * x) * x ^ 2 by ring, hMx]
  -- the target, after multiplying by `M`
  have key : 2 * Real.pi - 3 * Real.pi / K <
      2 * (16 * K ^ 2 - 17 * K - 1) * x - Real.pi * x ^ 2 / 2 := by
    rw [hx, hM]
    rw [← sub_pos]
    have e : 2 * (16 * K ^ 2 - 17 * K - 1) * (Real.pi / (16 * K ^ 2)) -
        Real.pi * (Real.pi / (16 * K ^ 2)) ^ 2 / 2 - (2 * Real.pi - 3 * Real.pi / K) =
        Real.pi * (448 * K ^ 3 - 64 * K ^ 2 - Real.pi ^ 2) / (512 * K ^ 4) := by
      field_simp
      ring
    rw [e]
    apply div_pos _ (by positivity)
    apply mul_pos hpi
    nlinarith
  rw [← h3] at key
  linarith

/-- **The final bound**: `min (τ + 2, 3 + 2 sin(π/k)) ≥ 3 + 2π/k - 4π/k²`. -/
theorem sin_bound {K : ℝ} (hK : 5 ≤ K) :
    3 + 2 * Real.pi / K - 4 * Real.pi / K ^ 2 ≤ 3 + 2 * Real.sin (Real.pi / K) := by
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_lt_four
  have hKpos : 0 < K := by linarith
  set x := Real.pi / K with hx
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ 1 := by rw [hx, div_le_one hKpos]; linarith
  have hsin : x - x ^ 3 / 4 < Real.sin x := by
    have := Real.sin_gt_sub_cube hx0; have : 0 < x ^ 3 := by positivity
    linarith
  -- `x³/2 ≤ 4π/K²`, i.e. `π²/(2K) ≤ 4`
  have hx3 : x ^ 3 / 2 ≤ 4 * Real.pi / K ^ 2 := by
    have e3 : x ^ 3 / 2 = Real.pi * Real.pi ^ 2 / (2 * K ^ 3) := by rw [hx]; field_simp
    rw [e3, div_le_div_iff₀ (by positivity) (by positivity)]
    have h16 : Real.pi ^ 2 ≤ 16 := by nlinarith
    have hK2 : 0 < Real.pi * K ^ 2 := by positivity
    have h1 : Real.pi * K ^ 2 * Real.pi ^ 2 ≤ Real.pi * K ^ 2 * 16 :=
      mul_le_mul_of_nonneg_left h16 hK2.le
    have h2 : 0 ≤ Real.pi * K ^ 2 * (8 * K - 16) := mul_nonneg hK2.le (by linarith)
    nlinarith
  have e : 2 * Real.pi / K = 2 * x := by rw [hx]; ring
  rw [e]
  nlinarith

/-- **Arithmetic step of Case A**: for `K ≥ 5`, `τ + 2 = 3 + 2π/K - 3π/K²` (with `τ = 1 + (2π - 3π/K)/K`) is at least `3 + 2π/K - 4π/K²`, since `3π/K² ≤ 4π/K²`. Used in `F2FRuns.main` to turn `T ≥ F(p) + 2 ≥ τ + 2` from `early_antipode` into the target bound. -/
theorem tau_bound {K : ℝ} (hK : 5 ≤ K) :
    3 + 2 * Real.pi / K - 4 * Real.pi / K ^ 2 ≤ (1 + (2 * Real.pi - 3 * Real.pi / K) / K) + 2 := by
  have hKpos : 0 < K := by linarith
  have e : (1 + (2 * Real.pi - 3 * Real.pi / K) / K) + 2 =
      3 + 2 * Real.pi / K - 3 * Real.pi / K ^ 2 := by field_simp; ring
  rw [e]
  have : 3 * Real.pi / K ^ 2 ≤ 4 * Real.pi / K ^ 2 :=
    div_le_div_of_nonneg_right (by linarith [Real.pi_pos]) (by positivity)
  linarith

/-! ## The runs

The run family `F2FRuns` and its lemmas (`first`, `F`, `F_spec`, `agree`, `late_pair`,
`late_late`, `early_antipode`, `early_count`) are in `Survey/Evacuation/Lemmas/DiskF2FRuns.lean`
(hub task 674; `F2FFamily` here before). -/

section Family

variable {k : ℕ} {run : E → Fin k → ℝ → E} {T : ℝ}

/-- **The grid argument, `k ≥ 5`**: `T ≥ 3 + 2π/k - 4π/k²`. -/
theorem F2FRuns.main (h : F2FRuns k run T) (hk5 : 5 ≤ k) :
    3 + 2 * Real.pi / k - 4 * Real.pi / (k : ℝ) ^ 2 ≤ T := by
  classical
  have hk : 0 < k := by omega
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_lt_four
  set K : ℝ := (k : ℝ) with hKdef
  have hK : (5 : ℝ) ≤ K := by rw [hKdef]; exact_mod_cast hk5
  have hKpos : (0 : ℝ) < K := by linarith
  set τ : ℝ := 1 + (2 * Real.pi - 3 * Real.pi / K) / K with hτ
  have hτ1 : 1 ≤ τ := by
    have h35 : 3 * Real.pi / K ≤ 3 * Real.pi / 5 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hK
    have : 0 ≤ (2 * Real.pi - 3 * Real.pi / K) / K := div_nonneg (by linarith) hKpos.le
    linarith
  set F := h.F hk with hFdef
  by_cases hA : ∃ p ∈ S1, τ ≤ F p ∧ F p < 3
  · obtain ⟨p, hp, hτp, hp3⟩ := hA
    have := h.early_antipode hk hp hp3
    have := tau_bound hK
    linarith
  push Not at hA
  have hdich : ∀ p ∈ S1, F p < 3 → F p < τ := by
    intro p hp h3
    by_contra hc
    push Not at hc
    exact absurd (hA p hp hc) (not_le.mpr h3)
  -- the grid
  set M : ℕ := 16 * k ^ 2 with hM
  set D : ℕ := 16 * k with hD
  have hMR : (M : ℝ) = 16 * K ^ 2 := by rw [hM, hKdef]; push_cast; ring
  have hDR : (D : ℝ) = 16 * K := by rw [hD, hKdef]; push_cast; ring
  have h3D : 3 * D + 1 ≤ M := by rw [hM, hD]; nlinarith
  have hM2 : 2 ≤ M := by omega
  have hMpos : (0 : ℝ) < M := by rw [hMR]; positivity
  set d : ℝ := 2 * Real.sin (Real.pi / M) with hd
  have hdpos : 0 < d := by
    have hM2R : (2 : ℝ) ≤ M := by exact_mod_cast hM2
    have : Real.pi / M < Real.pi := by
      rw [div_lt_iff₀ hMpos]; nlinarith
    have := Real.sin_pos_of_pos_of_lt_pi (div_pos hpi hMpos) this
    linarith
  -- the count of the early points
  have hcount : ∀ n : ℕ, n < D → ∀ P : Finset E, (M : ℝ) - n - 1 ≤ P.card →
      (∀ e ∈ P, e ∈ S1 ∧ F e < τ) → (∀ e₁ ∈ P, ∀ e₂ ∈ P, e₁ ≠ e₂ → d ≤ dist e₁ e₂) →
        False := by
    intro n hn P hcard hP hsep
    have hb := le_trans (mul_le_mul_of_nonneg_right hcard hdpos.le)
      (h.early_count hk hτ1 P hP hdpos hsep)
    have hnR : (n : ℝ) < 16 * K := by
      have : (n : ℝ) < (D : ℝ) := by exact_mod_cast hn
      linarith
    have hc := count_contra hK (Nat.cast_nonneg n) hnR
    rw [← hMR, ← hd] at hc
    have hτK : K * (τ - 1) = 2 * Real.pi - 3 * Real.pi / K := by rw [hτ]; field_simp; ring
    nlinarith
  by_cases hL : ∃ u ∈ S1, 3 ≤ F u
  swap
  · -- no late exit: every grid point is early
    push Not at hL
    exfalso
    have hinj : Set.InjOn (gridPt M) (Finset.range M) := by
      intro a ha b hb hab
      by_contra hne
      have := gridPt_sep hM2 (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) hne
      rw [hab, dist_self] at this
      linarith
    apply hcount 0 (by omega) ((Finset.range M).image (gridPt M))
    · rw [Finset.card_image_of_injOn hinj, Finset.card_range]; push_cast; linarith
    · intro e he
      obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp he
      exact ⟨gridPt_mem M l, hdich _ (gridPt_mem M l) (hL _ (gridPt_mem M l))⟩
    · intro e₁ he₁ e₂ he₂ hne
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he₁
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp he₂
      have hab : a ≠ b := fun he => hne (by rw [he])
      exact gridPt_sep hM2 (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) hab
  obtain ⟨u, hu, hu3⟩ := hL
  obtain ⟨θ1, -, -, hθ1⟩ := exists_angle ⟨u, hu⟩
  change circlePoint θ1 = u at hθ1
  let Q : ℕ → E := fun j => circlePoint (θ1 + 2 * Real.pi * j / M)
  have hQS : ∀ j, Q j ∈ S1 := fun j => circlePoint_mem_sphere _
  have hQ0 : Q 0 = u := by
    show circlePoint (θ1 + 2 * Real.pi * ((0 : ℕ) : ℝ) / M) = u
    rw [Nat.cast_zero, mul_zero, zero_div, add_zero, hθ1]
  have hQM : Q M = u := by
    show circlePoint (θ1 + 2 * Real.pi * (M : ℝ) / M) = u
    rw [show θ1 + 2 * Real.pi * (M : ℝ) / M = θ1 + 2 * Real.pi by field_simp,
      circlePoint_add_two_pi, hθ1]
  have hQsep : ∀ a b, a < M → b < M → a ≠ b → d ≤ dist (Q a) (Q b) := by
    intro a b ha hb hab
    show d ≤ dist (circlePoint (θ1 + 2 * Real.pi * a / M)) (circlePoint (θ1 + 2 * Real.pi * b / M))
    rw [dist_rotate]
    exact gridPt_sep hM2 ha hb hab
  have hchord : ∀ a b : ℕ, (b : ℝ) + D ≤ a → (a : ℝ) + D ≤ b + M →
      2 * Real.sin (Real.pi / K) ≤ dist (Q a) (Q b) := by
    intro a b h1 h2
    have hc2 : Real.pi / K ≤ Real.pi / 2 :=
      div_le_div_of_nonneg_left hpi.le (by norm_num) (by linarith)
    have e : θ1 + 2 * Real.pi * a / M - (θ1 + 2 * Real.pi * b / M) =
        2 * Real.pi * ((a : ℝ) - b) / M := by ring
    apply chord_ge (by positivity) hc2
    · rw [e, le_div_iff₀ hMpos]
      have : 2 * (Real.pi / K) * M = 2 * Real.pi * D := by
        rw [hMR, hDR]; field_simp; try ring
      rw [this]
      nlinarith
    · rw [e, div_le_iff₀ hMpos]
      have : (2 * Real.pi - 2 * (Real.pi / K)) * M = 2 * Real.pi * (M - D) := by
        rw [hMR, hDR]; field_simp; try ring
      rw [this]
      nlinarith
  have hfin : 3 + 2 * Real.sin (Real.pi / K) ≤ T := by
    by_cases hfar : ∃ j, D ≤ j ∧ j + D ≤ M ∧ 3 ≤ F (Q j)
    · obtain ⟨j, hj1, hj2, hj3⟩ := hfar
      have hlate := h.late_late hk (hQS j) hu hj3 hu3
      have hch := hchord j 0 (by simp only [Nat.cast_zero, zero_add]; exact_mod_cast hj1)
        (by simp only [Nat.cast_zero, zero_add]; exact_mod_cast hj2)
      rw [hQ0] at hch
      linarith
    push Not at hfar
    -- the largest late index below `D`, on either side of `u`
    set Sx := (Finset.range D).filter (fun j => 3 ≤ F (Q j)) with hSx
    have hSxne : Sx.Nonempty := ⟨0, by
      rw [hSx, Finset.mem_filter, Finset.mem_range, hQ0]; exact ⟨by omega, hu3⟩⟩
    set x := Sx.max' hSxne with hx
    have hxmem := Finset.mem_filter.mp (Finset.max'_mem Sx hSxne)
    rw [← hx, Finset.mem_range] at hxmem
    have hxmax : ∀ j, j < D → x < j → F (Q j) < 3 := by
      intro j hj hxj
      by_contra hc
      push Not at hc
      have := Finset.le_max' Sx j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hc⟩)
      rw [← hx] at this
      omega
    set Sy := (Finset.range D).filter (fun j => 3 ≤ F (Q (M - j))) with hSy
    have hSyne : Sy.Nonempty := ⟨0, by
      rw [hSy, Finset.mem_filter, Finset.mem_range, Nat.sub_zero, hQM]; exact ⟨by omega, hu3⟩⟩
    set y := Sy.max' hSyne with hy
    have hymem := Finset.mem_filter.mp (Finset.max'_mem Sy hSyne)
    rw [← hy, Finset.mem_range] at hymem
    have hymax : ∀ j, j < D → y < j → F (Q (M - j)) < 3 := by
      intro j hj hyj
      by_contra hc
      push Not at hc
      have := Finset.le_max' Sy j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hc⟩)
      rw [← hy] at this
      omega
    have hearly : ∀ j, x < j → j < M - y → F (Q j) < τ := by
      intro j hxj hjy
      apply hdich _ (hQS j)
      by_cases h1 : j < D
      · exact hxmax j h1 hxj
      by_cases h2 : j + D ≤ M
      · exact hfar j (by omega) h2
      · have := hymax (M - j) (by omega) (by omega)
        rwa [show M - (M - j) = j by omega] at this
    by_cases hn : x + y < D
    · exfalso
      have hinj : Set.InjOn Q (Finset.Ioo x (M - y)) := by
        intro a ha b hb hab
        by_contra hne
        have ha' := Finset.mem_Ioo.mp ha
        have hb' := Finset.mem_Ioo.mp hb
        have := hQsep a b (by omega) (by omega) hne
        rw [hab, dist_self] at this
        linarith
      apply hcount (x + y) hn ((Finset.Ioo x (M - y)).image Q)
      · rw [Finset.card_image_of_injOn hinj, Nat.card_Ioo]
        have e : M - y - x - 1 + (x + y) + 1 = M := by omega
        have e' := congrArg (Nat.cast (R := ℝ)) e
        push_cast at e' ⊢
        linarith
      · intro e he
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp he
        rw [Finset.mem_Ioo] at hj
        exact ⟨hQS j, hearly j hj.1 hj.2⟩
      · intro e₁ he₁ e₂ he₂ hne
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he₁
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp he₂
        have ha' := Finset.mem_Ioo.mp ha
        have hb' := Finset.mem_Ioo.mp hb
        have hab : a ≠ b := fun he => hne (by rw [he])
        exact hQsep a b (by omega) (by omega) hab
    push Not at hn
    have hlate := h.late_late hk (hQS (M - y)) (hQS x) hymem.2 hxmem.2
    have hcast : ((M - y : ℕ) : ℝ) = (M : ℝ) - y := by rw [Nat.cast_sub (by omega)]
    have h1 : (x : ℝ) + y + D ≤ M := by exact_mod_cast (show x + y + D ≤ M by omega)
    have h2 : (D : ℝ) ≤ x + y := by exact_mod_cast hn
    have hch := hchord (M - y) x (by rw [hcast]; linarith) (by rw [hcast]; linarith)
    linarith
  have := sin_bound hK
  linarith

/-- **The deadline of a face-to-face family**: `T ≥ 3 + 2π/k - 4π/k²` for every team. -/
theorem F2FRuns.deadline (h : F2FRuns k run T) (hk : 1 ≤ k) :
    3 + 2 * Real.pi / k - 4 * Real.pi / (k : ℝ) ^ 2 ≤ T := by
  by_cases hk5 : 5 ≤ k
  · exact F2FRuns.main h hk5
  have hk0 : 0 < k := by omega
  have hall : DiskPairLower.AllFamily k run T := by
    refine ⟨h.start, h.speed, ?_, h.reach⟩
    intro p q hp hq s hs0 hnp hnq i
    have hFp : s < h.F hk0 p := by
      by_contra hc
      push Not at hc
      obtain ⟨h1, ⟨j, hj⟩, -⟩ := h.F_spec hk0 hp
      exact hnp j _ (by linarith) hc hj
    have hFq : s < h.F hk0 q := by
      by_contra hc
      push Not at hc
      obtain ⟨h1, ⟨j, hj⟩, -⟩ := h.F_spec hk0 hq
      exact hnq j _ (by linarith) hc hj
    rcases le_total (h.F hk0 p) (h.F hk0 q) with hle | hle
    · exact h.agree hk0 hp hq hle i hs0 hFp.le
    · exact (h.agree hk0 hq hp hle i hs0 hFq.le).symm
  have hT := DiskPairLower.all_lower hk hall
  have hKpos : (0 : ℝ) < k := by exact_mod_cast hk0
  have hK4 : (k : ℝ) ≤ 4 := by exact_mod_cast (show k ≤ 4 by omega)
  have e : 2 * Real.pi / k - 4 * Real.pi / (k : ℝ) ^ 2 =
      Real.pi / k + Real.pi * ((k : ℝ) - 4) / (k : ℝ) ^ 2 := by field_simp; ring
  have : Real.pi * ((k : ℝ) - 4) / (k : ℝ) ^ 2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le (by linarith))
      (by positivity)
  linarith

end Family

/-! ## The generated models -/

/-- The fault-free instance with the exit `p`. -/
noncomputable def oInst (k : ℕ) (p : E) : SearchInstance :=
  { instanceOf .disk .one k with hidden := p, exits := {p} }

/-- **Well-formedness of the exit instance**: for a team size `k ≥ 1` and an exit `p` on the unit circle, `oInst k p` (one exit `p`, no faulty robot) is a `WellFormed` instance of the generated model `Models.parts_disk_many_f2f`. The side conditions are the exit being on the circle, a singleton exit set (card `1`) and an empty faulty set (card `≤ 0`). Used in `many_f2f_family` to apply the model's start, speed and communication clauses and the solving hypothesis to `oInst A.1.k p`. -/
theorem oInst_wf {k : ℕ} (hk : 1 ≤ k) {p : E} (hp : p ∈ S1) :
    WellFormed Models.parts_disk_many_f2f (oInst k p) := by
  refine ⟨hk, ?_, ⟨hp, rfl, rfl, Finset.mem_singleton_self _⟩, hk, hk, ?_,
    (by first | trivial | exact ⟨fun _ => one_pos, fun _ => rfl⟩ | exact ⟨fun _ => one_pos, rfl, le_rfl, fun _ _ => rfl⟩), fun h => nomatch h⟩
  · show ({p} : Finset E).card = 1; simp
  · show (∅ : Finset ℕ).card ≤ 0; simp

/-- **Runs of a fault-free face-to-face algorithm form an `F2FRuns` family**: for an algorithm `A` of `Models.model_disk_many_f2f` that solves every admitted instance, the runs `p ↦ A.1.γ (oInst A.1.k p) A.1.coins` for exits `p ∈ S1` satisfy the four clauses of `F2FRuns` (start, speed, face-to-face causality via `Cone.F2FCausal.of_sameRun` from the communication clause, and every robot reaching the exit by `A.1.T`). Uses `oInst_wf`. Verified use: `lb_Czyzowicz2014Evacuating_disk_many_f2f_0`, through `F2FRuns.deadline`. -/
theorem many_f2f_family (A : Models.model_disk_many_f2f.Algo)
    (hsol : ∀ w, Models.model_disk_many_f2f.admits A w → Models.model_disk_many_f2f.Solves A w) :
    F2FRuns A.1.k (fun p => A.1.γ (oInst A.1.k p) A.1.coins) A.1.T := by
  obtain ⟨hk, hstart, hspeed, -, hcomm, -, -, -⟩ := A.property
  have hk1 : 1 ≤ A.1.k := hk
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp i
    exact hstart _ (oInst_wf hk1 hp) _ i
  · intro p hp i
    exact hspeed _ (oInst_wf hk1 hp) i
  · intro p q hp hq
    exact Cone.F2FCausal.of_sameRun fun i s hne =>
      hcomm _ _ (oInst_wf hk1 hp) (oInst_wf hk1 hq)
        (by show SameShape _ _; simp [SameShape, oInst]) A.1.coins i s hne
  · intro p hp i
    have hS : ∀ i : Fin A.1.k, i.val ∉ (oInst A.1.k p).faulty → ∃ t, 0 ≤ t ∧ t ≤ A.1.T ∧
        ∃ e ∈ (oInst A.1.k p).exits, A.1.γ (oInst A.1.k p) A.1.coins i t = e :=
      hsol ⟨oInst A.1.k p, oInst_wf hk1 hp⟩ rfl
    obtain ⟨t, ht0, htT, e, he, het⟩ := hS i (by simp [oInst, instanceOf])
    exact ⟨t, ht0, htT, het.trans (Finset.mem_singleton.mp he)⟩

/-- **Runs of a crash-fault face-to-face algorithm form an `F2FRuns` family**: same conclusion as `many_f2f_family` for `Models.model_disk_crash_f2f`, using the instances `fInst A.1.k p A.1.k` whose faulty index (`k`) lies outside the team, so no robot is faulty. Well-formedness comes from `fInst_wf`; the communication clause, which allows a crash or a find as cause of a difference, is weakened to `Cone.F2FCausal` by keeping the finder branches. Verified use: `lb_Czyzowicz2014Evacuating_disk_crash_f2f_1`, through `F2FRuns.deadline`. -/
theorem crash_f2f_family (A : Models.model_disk_crash_f2f.Algo)
    (hsol : ∀ w, Models.model_disk_crash_f2f.admits A w → Models.model_disk_crash_f2f.Solves A w) :
    F2FRuns A.1.k (fun p => A.1.γ (fInst A.1.k p A.1.k) A.1.coins) A.1.T := by
  have hadmOld : Admissible Models.parts_disk_crash_f2f A.val := A.property
  obtain ⟨hk, hstart, hspeed, -, hcomm, -, -, -⟩ := hadmOld
  have hk1 : 1 ≤ A.1.k := hk
  have hwf : ∀ p ∈ S1, WellFormed Models.parts_disk_crash_f2f (fInst A.1.k p A.1.k) :=
    fun p hp => fInst_wf rfl rfl rfl rfl hk1 hp _
      (by first | trivial | exact ⟨fun _ => one_pos, fun _ => rfl⟩ | exact ⟨fun _ => one_pos, rfl, le_rfl, fun _ _ => rfl⟩) (fun h => nomatch h)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp i
    exact hstart _ (hwf p hp) _ i
  · intro p hp i
    exact hspeed _ (hwf p hp) i
  · intro p q hp hq
    apply Cone.F2FCausal.of_sameRun
    intro i s hne
    obtain ⟨j, u, hu0, hus, h'⟩ :=
      hcomm _ _ (hwf p hp) (hwf q hq) (fInst_shape _ _ _ _ _) A.1.coins i s hne
    rcases h' with ⟨hl, -, hf⟩ | ⟨hl, -, hf⟩
    · exact ⟨j, u, hu0, hus, Or.inl ⟨hl, hf⟩⟩
    · exact ⟨j, u, hu0, hus, Or.inr ⟨hl, hf⟩⟩
  · intro p hp i
    have hS : ∀ i : Fin A.1.k, i.val ∉ (fInst A.1.k p A.1.k).faulty → ∃ t, 0 ≤ t ∧
        t ≤ A.1.T ∧ ∃ e ∈ (fInst A.1.k p A.1.k).exits,
          A.1.γ (fInst A.1.k p A.1.k) A.1.coins i t = e :=
      hsol ⟨fInst A.1.k p A.1.k, hwf p hp⟩ rfl
    obtain ⟨t, ht0, htT, e, he, het⟩ := hS i (by
      simp only [fInst, Finset.mem_singleton]; exact Nat.ne_of_lt i.isLt)
    exact ⟨t, ht0, htT, het.trans (Finset.mem_singleton.mp he)⟩

/-- **Runs of a Byzantine face-to-face algorithm form an `F2FRuns` family**: same conclusion as `many_f2f_family` for `Models.model_disk_byzantine_f2f`, on the instances `fInst A.1.k p A.1.k` whose faulty index lies outside the team. Well-formedness comes from `fInst_wf`; the communication clause gives news of a find, and `news_found` shows that it comes from a robot at an exit. Verified use: `lb_Czyzowicz2014Evacuating_disk_byzantine_f2f_1`, through `F2FRuns.deadline`. -/
theorem byzantine_f2f_family (A : Models.model_disk_byzantine_f2f.Algo)
    (hsol : ∀ w, Models.model_disk_byzantine_f2f.admits A w →
      Models.model_disk_byzantine_f2f.Solves A w) :
    F2FRuns A.1.k (fun p => A.1.γ (fInst A.1.k p A.1.k) A.1.coins) A.1.T := by
  have hadmOld : Admissible Models.parts_disk_byzantine_f2f A.val := A.property
  obtain ⟨hk, hstart, hspeed, -, hcomm, -, -, -⟩ := hadmOld
  have hk1 : 1 ≤ A.1.k := hk
  have hwf : ∀ p ∈ S1, WellFormed Models.parts_disk_byzantine_f2f (fInst A.1.k p A.1.k) :=
    fun p hp => fInst_wf rfl rfl rfl rfl hk1 hp _
      (by first | trivial | exact ⟨fun _ => one_pos, fun _ => rfl⟩ | exact ⟨fun _ => one_pos, rfl, le_rfl, fun _ _ => rfl⟩) (fun h => nomatch h)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp i
    exact hstart _ (hwf p hp) _ i
  · intro p hp i
    exact hspeed _ (hwf p hp) i
  · intro p q hp hq i s hne
    obtain ⟨j, u, hu0, hus, hnews⟩ :=
      hcomm _ _ (hwf p hp) (hwf q hq) (fInst_shape _ _ _ _ _) A.1.coins i s hne
    rcases news_found (Or.inr rfl) hu0 hnews with ⟨-, hf⟩ | ⟨-, hf⟩
    · exact ⟨j, u, hu0, hus, Or.inl hnews.1, Or.inl hf⟩
    · exact ⟨j, u, hu0, hus, Or.inl hnews.1, Or.inr hf⟩
  · intro p hp i
    have hS : ∀ i : Fin A.1.k, i.val ∉ (fInst A.1.k p A.1.k).faulty → ∃ t, 0 ≤ t ∧
        t ≤ A.1.T ∧ ∃ e ∈ (fInst A.1.k p A.1.k).exits,
          A.1.γ (fInst A.1.k p A.1.k) A.1.coins i t = e :=
      hsol ⟨fInst A.1.k p A.1.k, hwf p hp⟩ rfl
    obtain ⟨t, ht0, htT, e, he, het⟩ := hS i (by
      simp only [fInst, Finset.mem_singleton]; exact Nat.ne_of_lt i.isLt)
    exact ⟨t, ht0, htT, het.trans (Finset.mem_singleton.mp he)⟩

/-- `C k⁻²` in the generated form. -/
theorem rpow_neg_two_eq (k : ℕ) (C : ℝ) :
    C * ((k : ℝ) ^ ((-(2 : ℝ)) : ℝ)) = C / (k : ℝ) ^ 2 := by
  rw [Real.rpow_neg (Nat.cast_nonneg k), Real.rpow_two, div_eq_mul_inv]

/-- **`obligation_lb_Czyzowicz2014Evacuating_disk_many_f2f_0`** ([Czyzowicz2014Evacuating]
Lemma 1, Theorem 9): every team `k` needs `3 + 2π/k - 4π k⁻²` (attained: the instance
itself). -/
theorem lb_Czyzowicz2014Evacuating_disk_many_f2f_0 :
    Claims.evacuation.obligation_lb_Czyzowicz2014Evacuating_disk_many_f2f_0
      Models.model_disk_many_f2f Models.model_disk_many_f2f_assumptions := by
  refine ⟨4 * Real.pi, ?_⟩
  intro A hsol w₀ hw₀ _ ε hε
  refine ⟨w₀, hw₀, rfl, ?_⟩
  have hk0 : w₀.1.k = A.1.k := hw₀
  have hT := F2FRuns.deadline (many_f2f_family A hsol) A.property.1
  show _ ≤ A.1.dist.expect (fun _ => A.1.T)
  rw [SearchDistribution.expect_const]
  show 3 + 2 * Real.pi / ((w₀.1.k : ℕ) : ℝ) -
    4 * Real.pi * (((w₀.1.k : ℕ) : ℝ) ^ ((-(2 : ℝ)) : ℝ)) - ε ≤ A.1.T
  rw [hk0, rpow_neg_two_eq]
  linarith

/-- **`obligation_lb_Czyzowicz2014Evacuating_disk_crash_f2f_1`**: every team `k` needs
`3 + 2π/k - 4π k⁻²`, already without a crash (attained: the instance itself). -/
theorem lb_Czyzowicz2014Evacuating_disk_crash_f2f_1 :
    Claims.evacuation.obligation_lb_Czyzowicz2014Evacuating_disk_crash_f2f_1
      Models.model_disk_crash_f2f Models.model_disk_crash_f2f_assumptions := by
  refine ⟨4 * Real.pi, ?_⟩
  intro A hsol w₀ hw₀ _ ε hε
  refine ⟨w₀, hw₀, rfl, ?_⟩
  have hk0 : w₀.1.k = A.1.k := hw₀
  have hT := F2FRuns.deadline (crash_f2f_family A hsol) A.property.1
  show _ ≤ A.1.dist.expect (fun _ => A.1.T)
  rw [SearchDistribution.expect_const]
  show 3 + 2 * Real.pi / ((w₀.1.k : ℕ) : ℝ) -
    4 * Real.pi * (((w₀.1.k : ℕ) : ℝ) ^ ((-(2 : ℝ)) : ℝ)) - ε ≤ A.1.T
  rw [hk0, rpow_neg_two_eq]
  linarith

/-- **`obligation_lb_Czyzowicz2014Evacuating_disk_byzantine_f2f_1`**: every team `k` needs
`3 + 2π/k - 4π k⁻²`, already without a faulty robot (attained: the instance itself). -/
theorem lb_Czyzowicz2014Evacuating_disk_byzantine_f2f_1 :
    Claims.evacuation.obligation_lb_Czyzowicz2014Evacuating_disk_byzantine_f2f_1
      Models.model_disk_byzantine_f2f Models.model_disk_byzantine_f2f_assumptions := by
  refine ⟨4 * Real.pi, ?_⟩
  intro A hsol w₀ hw₀ _ ε hε
  refine ⟨w₀, hw₀, rfl, ?_⟩
  have hk0 : w₀.1.k = A.1.k := hw₀
  have hT := F2FRuns.deadline (byzantine_f2f_family A hsol) A.property.1
  show _ ≤ A.1.dist.expect (fun _ => A.1.T)
  rw [SearchDistribution.expect_const]
  show 3 + 2 * Real.pi / ((w₀.1.k : ℕ) : ℝ) -
    4 * Real.pi * (((w₀.1.k : ℕ) : ℝ) ^ ((-(2 : ℝ)) : ℝ)) - ε ≤ A.1.T
  rw [hk0, rpow_neg_two_eq]
  linarith

end MobilityMatters.Survey.EvacuationRows.DiskF2FLower
