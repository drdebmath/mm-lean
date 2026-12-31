module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkGeometry
public import MobilityMatters.Survey.UniformCircleFormation.Shared.FasfCwCases
public import MobilityMatters.Survey.UniformCircleFormation.Shared.FsuoArgPolar
public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupFsuoAccIso
public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupAccNormPolar
public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupAccPolyCw

@[expose] public section

/-!
# Shared: regular-polygon steps, order isomorphisms from a monotone map, and the walker slot

| Source | Lean name | Status |
| --- | --- | --- |
| Flocchini2017Uniform, Lemma 5.3.11 pp. 66–67, Thm 5.4.3 pp. 73–75 (helpers) | `dfps_poly_step`, `dfps_iso_of_mono`, `dfps_iso_transfer`, `dfps_slot` | PROVED |

Replaces the identical proofs `fsuo_*` (AsyncFiveSymUnlockedOrdLanding) and `mslc_*`
(AsyncManyLinkSymLandingCorr) of the polygon lemmas (with the polar and sum helpers they use), of
`iso_of_mono`, `iso_transfer` and `slot`.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- For `0 < r`, the clockwise angle `cw c` from the polar point of radius `r` and angle `s` around `c` to the polar point of radius `r` and angle `t` is `s - t`, reduced modulo `2 * Real.pi` into `[0, 2 * Real.pi)` by `toIcoMod Real.two_pi_pos 0`. The angles `s` and `t` are unrestricted. -/
theorem dfps_cw_polar (c : P) {r : ℝ} (hr : 0 < r) (s t : ℝ) :
    cw c (c + !₂[r * Real.cos s, r * Real.sin s]) (c + !₂[r * Real.cos t, r * Real.sin t]) =
      toIcoMod Real.two_pi_pos 0 (s - t) := ucf_cw_polar c hr s t

/-- The clockwise angle `cw c` from `polyVertex c r φ n a` to `polyVertex c r φ n j` is the difference of their polar angles, `2 * Real.pi * a / n - 2 * Real.pi * j / n`, reduced modulo `2 * Real.pi` into `[0, 2 * Real.pi)` by `toIcoMod Real.two_pi_pos 0`. Only `0 < r` is assumed; `φ`, `n`, `a` and `j` are unrestricted. -/
theorem dfps_poly_cw (c : P) {r : ℝ} (hr : 0 < r) (φ : ℝ) (n a j : ℕ) :
    cw c (polyVertex c r φ n a) (polyVertex c r φ n j) =
      toIcoMod Real.two_pi_pos 0 (2 * Real.pi * a / n - 2 * Real.pi * j / n) := ucf_poly_cw c hr φ n a j

/-- For `0 < n` and `m < n`, stepping `m` places backwards from vertex `a` in the regular `n`-gon with centre `c`, radius `r` and phase `φ`, namely to `polyVertex c r φ n ((a + n - m) % n)`, moves clockwise by exactly `2 * m * Real.pi / n`. Also assumes `0 < r`; `φ` and `a` are unrestricted. -/
theorem dfps_poly_w (c : P) {r : ℝ} (hr : 0 < r) (φ : ℝ) {n : ℕ} (hn : 0 < n) (a : ℕ)
    {m : ℕ} (hm : m < n) :
    cw c (polyVertex c r φ n a) (polyVertex c r φ n ((a + n - m) % n)) =
      2 * m * Real.pi / n := ucf_poly_w c hr φ hn a hm

/-- For `0 ≤ r`, the point `c + !₂[r * Real.cos s, r * Real.sin s]` lies at distance `r` from `c`. Thin application of `ucf_norm_polar`. -/
theorem dfps_norm_polar (c : P) {r : ℝ} (hr : 0 ≤ r) (s : ℝ) :
    ‖c + !₂[r * Real.cos s, r * Real.sin s] - c‖ = r :=
  ucf_norm_polar c hr s

/-- For `1 < n`, the cosines and the sines of the `n` equally spaced angles each sum to `0`. Thin application of `ucf_sum_cos_sin`. -/
theorem dfps_sum_cos_sin (φ : ℝ) {n : ℕ} (hn : 1 < n) :
    ∑ j ∈ Finset.range n, Real.cos (φ + 2 * Real.pi * j / n) = 0 ∧
      ∑ j ∈ Finset.range n, Real.sin (φ + 2 * Real.pi * j / n) = 0 :=
  ucf_sum_cos_sin φ hn

/-- Every vertex of the regular `n`-gon is at distance `r` from `c`. Thin application of `ucf_poly_norm`. -/
theorem dfps_poly_norm (c : P) {r : ℝ} (hr : 0 ≤ r) (φ : ℝ) (n j : ℕ) :
    ‖polyVertex c r φ n j - c‖ = r :=
  ucf_poly_norm c hr φ n j

/-- The vertex set of a regular `n`-gon has smallest enclosing disc centred at `c` with radius `r`. Thin application of `ucf_poly_center`. -/
theorem dfps_poly_center (c : P) {r : ℝ} (hr : 0 < r) (φ : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    center ((Finset.range n).image (polyVertex c r φ n)) = c ∧
      radius ((Finset.range n).image (polyVertex c r φ n)) = r :=
  ucf_poly_center c hr φ hn

/-- Consecutive vertices of a regular `n`-gon are at most `2π/n` apart clockwise. -/
theorem dfps_poly_step {c : P} {r : ℝ} (hr : 0 < r) (φ : ℝ) {n : ℕ} (hn : 2 ≤ n)
    {x : P} (hx : x ∈ (Finset.range n).image (polyVertex c r φ n)) :
    cw c x (cwNext ((Finset.range n).image (polyVertex c r φ n)) x) ≤ 2 * Real.pi / n := by
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx
  have hn0 : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hw := dfps_poly_w c hr φ hn0 a (show 1 < n by omega)
  rw [Nat.cast_one, mul_one] at hw
  have hb : polyVertex c r φ n ((a + n - 1) % n) ∈ (Finset.range n).image (polyVertex c r φ n) :=
    Finset.mem_image_of_mem _ (Finset.mem_range.2 (Nat.mod_lt _ hn0))
  have hne : polyVertex c r φ n ((a + n - 1) % n) ≠ polyVertex c r φ n a := by
    intro h
    rw [h, fc_cw_self] at hw
    have : (0 : ℝ) < 2 * Real.pi / n := div_pos (by positivity) hnR
    linarith
  have hmem : polyVertex c r φ n ((a + n - 1) % n) ∈
      ((Finset.range n).image (polyVertex c r φ n)).erase (polyVertex c r φ n a) :=
    Finset.mem_erase.2 ⟨hne, hb⟩
  have h := (fc_next_spec ⟨_, hmem⟩).2 _ hmem
  rw [(dfps_poly_center c hr φ hn).1, hw] at h
  exact h

/-- A bijection fixing `e` and strictly monotone in the clockwise angle from `e` is an order
isomorphism. -/
theorem dfps_iso_of_mono {A B : Finset P} (hCA : ¬ IsCoRadial A)
    (hCB : ¬ IsCoRadial B) (hc : center B = center A) {k : P → P}
    (hmap : ∀ x ∈ A, k x ∈ B) (hsurj : ∀ y ∈ B, ∃ x ∈ A, k x = y) {e : P} (he : e ∈ A)
    (hke : k e = e)
    (hmono : ∀ x ∈ A, ∀ y ∈ A, cw (center A) e x < cw (center A) e y →
      cw (center A) e (k x) < cw (center A) e (k y)) : IsOrderIso A B k := by
  have hiff : ∀ x ∈ A, ∀ y ∈ A, cw (center A) e (k x) < cw (center A) e (k y) →
      cw (center A) e x < cw (center A) e y := by
    intro x hx y hy h
    rcases lt_trichotomy (cw (center A) e x) (cw (center A) e y) with h1 | h1 | h1
    · exact h1
    · rw [fc_theta_inj hCA hx hy h1] at h; exact (lt_irrefl _ h).elim
    · exact (lt_asymm h (hmono y hy x hx h1)).elim
  have hinj : Set.InjOn k (A : Set P) := by
    intro x hx y hy hxy
    rcases lt_trichotomy (cw (center A) e x) (cw (center A) e y) with h1 | h1 | h1
    · have := hmono x hx y hy h1; rw [hxy] at this; exact (lt_irrefl _ this).elim
    · exact fc_theta_inj hCA hx hy h1
    · have := hmono y hy x hx h1; rw [hxy] at this; exact (lt_irrefl _ this).elim
  have himg : A.image k = B := by
    ext y
    constructor
    · intro hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      exact hmap x hx
    · intro hy
      obtain ⟨x, hx, rfl⟩ := hsurj y hy
      exact Finset.mem_image_of_mem k hx
  have hcard : B.card = A.card := by rw [← himg, Finset.card_image_of_injOn hinj]
  have heB : e ∈ B := hke ▸ hmap e he
  refine mlg_iso_congr (ucf_acc_iso hCA hCB hcard he heB) (fun z hz => ?_)
  obtain ⟨j, hj, hjz⟩ := mlg_seq_surj hCB heB (hmap z hz)
  have hr := fc_seq_rank hCB heB j hj
  rw [hjz, hc] at hr
  have hfil : (B.filter fun b => cw (center A) e b < cw (center A) e (k z)) =
      (A.filter fun w => cw (center A) e w < cw (center A) e z).image k := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hb, hlt⟩
      obtain ⟨x, hx, rfl⟩ := hsurj b hb
      exact ⟨x, ⟨hx, hiff x hx z hz hlt⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hlt⟩, rfl⟩
      exact ⟨hmap x hx, hmono x hx z hz hlt⟩
  rw [hfil, Finset.card_image_of_injOn
    (hinj.mono (Finset.coe_subset.2 (Finset.filter_subset _ _)))] at hr
  change cwSeq B e ((A.filter fun w => cw (center A) e w < cw (center A) e z).card) = k z
  rw [hr, hjz]

/-- An order isomorphism `k` factored through an order isomorphism `f` gives one on the image. -/
theorem dfps_iso_transfer {A M B : Finset P} {f h k : P → P} (hf : IsOrderIso A M f)
    (hk : IsOrderIso A B k) (he : ∀ x ∈ A, h (f x) = k x) : IsOrderIso M B h := by
  refine ⟨⟨fun m hm => ?_, fun m1 hm1 m2 hm2 h12 => ?_, fun b hb => ?_⟩, fun m hm => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := hf.1.surjOn hm
    rw [he a ha]; exact hk.1.mapsTo ha
  · obtain ⟨a1, ha1, rfl⟩ := hf.1.surjOn hm1
    obtain ⟨a2, ha2, rfl⟩ := hf.1.surjOn hm2
    rw [he a1 ha1, he a2 ha2] at h12
    rw [hk.1.injOn ha1 ha2 h12]
  · obtain ⟨a, ha, rfl⟩ := hk.1.surjOn hb
    exact ⟨f a, hf.1.mapsTo ha, he a ha⟩
  · obtain ⟨a, ha, rfl⟩ := hf.1.surjOn (Finset.mem_coe.2 hm)
    rw [← hf.2 a ha, he _ (fc_next_mem ha), he a ha]
    exact hk.2 a ha


/-- A target reachable by `w` lies, seen clockwise from a fixed point `e₀ ≠ w` of `A`, on the
same side as `w` of every other point of `A`. -/
theorem dfps_slot {A : Finset P} {c e0 w t : P} (he0 : e0 ∈ A) (hne : e0 ≠ w)
    (hpw : 0 < cw c e0 w) (hr : SameSector c (A.erase w) w t) :
    ∀ e ∈ A, e ≠ w → (cw c e0 e < cw c e0 w → cw c e0 e < cw c e0 t) ∧
      (cw c e0 w < cw c e0 e → cw c e0 t < cw c e0 e) := by
  have he0' : e0 ∈ A.erase w := Finset.mem_erase.2 ⟨hne, he0⟩
  have h00 := fc_cw_self c e0
  have ht0 := fc_cw_mem c e0 t
  have hw0 := fc_cw_mem c e0 w
  unfold SameSector at hr
  rcases hr with h1 | h1
  · have k0 := h1 e0 he0'
    have hwe0 : cw c w e0 = cw c e0 e0 - cw c e0 w + 2 * Real.pi := by
      rcases ucf_cw_cases c e0 w e0 with ⟨h, -⟩ | ⟨-, h⟩
      · linarith
      · exact h
    have hwt : cw c e0 w ≤ cw c e0 t ∧ cw c w t = cw c e0 t - cw c e0 w := by
      rcases ucf_cw_cases c e0 w t with h | ⟨h, h'⟩
      · exact h
      · linarith
    intro e he hew
    refine ⟨fun hlt => by linarith [hwt.1], fun hlt => ?_⟩
    have k := h1 e (Finset.mem_erase.2 ⟨hew, he⟩)
    rcases ucf_cw_cases c e0 w e with ⟨-, h⟩ | ⟨h, -⟩
    · linarith [hwt.2]
    · linarith
  · have k0 := h1 e0 he0'
    have hte0 : 0 < cw c e0 t ∧ cw c t e0 = cw c e0 e0 - cw c e0 t + 2 * Real.pi := by
      rcases ucf_cw_cases c e0 t e0 with ⟨h, h'⟩ | ⟨h, h'⟩
      · have := (fc_cw_mem c t w).1; linarith
      · exact ⟨by linarith, h'⟩
    have htw : cw c e0 t ≤ cw c e0 w ∧ cw c t w = cw c e0 w - cw c e0 t := by
      rcases ucf_cw_cases c e0 t w with h | ⟨h, h'⟩
      · exact h
      · linarith [hte0.2]
    intro e he hew
    refine ⟨fun hlt => ?_, fun hlt => by linarith [htw.1]⟩
    have k := h1 e (Finset.mem_erase.2 ⟨hew, he⟩)
    rcases ucf_cw_cases c e0 t e with ⟨-, h⟩ | ⟨h, -⟩
    · linarith [htw.2]
    · exact h


end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
