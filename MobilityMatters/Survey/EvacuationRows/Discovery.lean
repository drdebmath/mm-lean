module

public import MobilityMatters.Survey.EvacuationDiskWirelessLower.Abstract

@[expose] public section

/-!
# The first discovery of the exit: two robots need time `1 + π`

Every family of runs of at most two robots that start at the centre of the unit disk,
move at unit speed, agree while no robot has reached the exit of either run (the causal
reading of the communication models of the survey) and in which **some** robot reaches
the exit of its run by the time `T` has `1 + π ≤ T`.

This is the classical "first discovery" bound of the disk: by the time `1 + x` two
unit-speed robots that start at the centre have explored at most `2x` of the boundary.
The source argument measures the explored part of the circle; as in
`EvacuationDiskWirelessLower/Abstract.lean`, the measure is replaced by a finite one:
`M` equally spaced exits, the first-hit time `F l` of the exit `l` in its own run, the
run of the exit found last (it agrees with every other run up to that run's first hit),
and the packing bound `counting_bound`, which gives `M · 2 sin (π/M) ≤ 2 (T - 1 + 2 sin (π/M))`;
letting `M → ∞` gives `1 + π ≤ T`.

The hypotheses are those of `WirelessLower.RunFamily`, except that only **one** robot
(the first finder) has to be at the exit by `T`; every robot has to reach the exit at
some time (the weighted goal asks for it).
-/

namespace MobilityMatters.Survey.EvacuationRows.Discovery

open MobilityMatters.Search
open MobilityMatters.Survey.EvacuationDisk
open MobilityMatters.Survey.EvacuationDisk.WirelessLower

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "S1" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1

/-- The hypotheses on a family of runs indexed by the exit: start at the centre, unit
speed, agreement while neither exit has been reached, every robot reaches the exit
eventually, and some robot reaches it by `T`. -/
structure DiscoveryFamily (k : ℕ) (run : E → Fin k → ℝ → E) (T : ℝ) : Prop where
  start : ∀ p ∈ S1, ∀ i, run p i 0 = 0
  speed : ∀ p ∈ S1, ∀ i, SpeedBounded 1 (run p i)
  agree : ∀ p q, p ∈ S1 → q ∈ S1 → ∀ s, 0 ≤ s →
    (∀ j u, 0 ≤ u → u ≤ s → run p j u ≠ p) →
    (∀ j u, 0 ≤ u → u ≤ s → run q j u ≠ q) → ∀ i, run p i s = run q i s
  reach : ∀ p ∈ S1, ∀ i, ∃ t, 0 ≤ t ∧ run p i t = p
  first : ∀ p ∈ S1, ∃ i t, 0 ≤ t ∧ t ≤ T ∧ run p i t = p

/-- **The finite core**: with `M ≥ 2` equally spaced exits,
`1 + (M - 2) · sin (π/M) ≤ T`. -/
theorem grid_bound {k : ℕ} (hk : 0 < k) (hk2 : k ≤ 2) {run : E → Fin k → ℝ → E} {T : ℝ}
    (h : DiscoveryFamily k run T) {M : ℕ} (hM2 : 2 ≤ M) :
    1 + ((M : ℝ) - 2) * Real.sin (Real.pi / M) ≤ T := by
  classical
  let pt : ℕ → E := gridPt M
  have hpt : ∀ l, pt l ∈ S1 := fun l => gridPt_mem M l
  have hex : ∀ l, ∃ F : ℝ, 0 ≤ F ∧ (∃ i, run (pt l) i F = pt l) ∧
      ∀ i t, 0 ≤ t → run (pt l) i t = pt l → F ≤ t := fun l =>
    team_hit_spec hk (h.speed _ (hpt l)) (fun i => h.reach _ (hpt l) i)
  choose F hF0 hFhit hFmin using hex
  have hF1 : ∀ l, 1 ≤ F l := by
    intro l
    obtain ⟨i, hi⟩ := hFhit l
    exact one_le_of_hit (h.start _ (hpt l) i) (h.speed _ (hpt l) i) (hpt l) (hF0 l) hi
  have agree_first : ∀ l l', F l ≤ F l' → ∀ i,
      run (pt l) i (F l) = run (pt l') i (F l) := by
    intro l l' hle i
    apply agree_at_limit (h.speed _ (hpt l) i) (h.speed _ (hpt l') i)
      (by linarith [hF1 l])
    intro s hs0 hsF
    apply h.agree _ _ (hpt l) (hpt l') s hs0
    · intro j u hu0 hus hu
      have := hFmin l j u hu0 hu
      linarith
    · intro j u hu0 hus hu
      have := hFmin l' j u hu0 hu
      linarith
  set d : ℝ := 2 * Real.sin (Real.pi / (M : ℝ)) with hd
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hdpos : 0 < d := by
    have : Real.pi / (M : ℝ) < Real.pi := by
      rw [div_lt_iff₀ hMpos]
      have : (2 : ℝ) ≤ M := by exact_mod_cast hM2
      nlinarith [Real.pi_pos]
    have := Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hMpos) this
    rw [hd]; linarith
  -- the run of the exit found last
  obtain ⟨q, hqM, hqmax⟩ := Finset.exists_max_image (Finset.range M) F
    ⟨0, Finset.mem_range.mpr (by omega)⟩
  -- the exit found last is found by `T`
  have hFqT : F q ≤ T := by
    obtain ⟨i, t, ht0, htT, ht⟩ := h.first _ (hpt q)
    exact (hFmin q i t ht0 ht).trans htT
  -- counting
  let toExit : ℕ → Exit := fun l => ⟨pt l, hpt l⟩
  let P : Finset Exit := (Finset.range M).image toExit
  have hinj : Set.InjOn toExit (Finset.range M) := by
    intro a ha b hb hab
    by_contra hne
    have hs := gridPt_sep hM2 (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) hne
    have : pt a = pt b := congrArg Exit.pos hab
    change gridPt M a = gridPt M b at this
    rw [this, dist_self] at hs
    linarith
  have hPcard : P.card = M := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hPne : P.Nonempty := ⟨toExit 0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr
    (by omega), rfl⟩⟩
  have hb := counting_bound (by omega) (run (pt q)) (h.start _ (hpt q))
    (h.speed _ (hpt q)) P hPne d hdpos
    (by
      intro e₁ he₁ e₂ he₂ hne
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he₁
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp he₂
      have hab : a ≠ b := fun h' => hne (by rw [h'])
      exact gridPt_sep hM2 (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) hab)
    (F q) (hF1 q)
    (by
      intro e he
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨i, hi⟩ := hFhit l
      have hag := agree_first l q (hqmax l hl) i
      rw [hi] at hag
      exact ⟨i, F l, hF0 l, hqmax l hl, hag.symm⟩)
  rw [hPcard] at hb
  have hkr : (k : ℝ) ≤ 2 := by exact_mod_cast hk2
  have hnn : 0 ≤ F q - 1 + d := by linarith [hF1 q]
  have h2 : (M : ℝ) * d ≤ 2 * (F q - 1 + d) :=
    hb.trans (mul_le_mul_of_nonneg_right hkr hnn)
  rw [hd] at h2
  nlinarith

/-- For every `η > 0` some `M ≥ 2` makes `(M - 2) · sin (π/M)` exceed `π - η`. -/
theorem exists_grid {η : ℝ} (hη : 0 < η) :
    ∃ M : ℕ, 2 ≤ M ∧ Real.pi - η < ((M : ℝ) - 2) * Real.sin (Real.pi / M) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (12 / η)
  refine ⟨n + 4, by omega, ?_⟩
  set m : ℝ := ((n + 4 : ℕ) : ℝ) with hm
  have hm4 : (4 : ℝ) ≤ m := by rw [hm]; push_cast; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have hmpos : 0 < m := by linarith
  have hmη : 12 / η < m := by rw [hm]; push_cast; linarith
  have hmη' : 12 < m * η := by rwa [div_lt_iff₀ hη] at hmη
  set y : ℝ := Real.pi / m with hy
  have hypos : 0 < y := div_pos Real.pi_pos hmpos
  have hym : y * m = Real.pi := by rw [hy]; field_simp
  have hy1 : y ≤ 1 := by
    rw [hy, div_le_one hmpos]; linarith [Real.pi_lt_four]
  have hsin := Real.sin_gt_sub_cube hypos
  have hm2 : 0 ≤ m - 2 := by linarith
  -- `(m - 2) sin y ≥ (m - 2)(y - y³/6) ≥ π - 2y - π y² / 6 ≥ π - 3 y`
  have h1 : (m - 2) * (y - y ^ 3 / 6) ≤ (m - 2) * Real.sin y :=
    mul_le_mul_of_nonneg_left hsin.le hm2
  have h2 : Real.pi - 3 * y ≤ (m - 2) * (y - y ^ 3 / 6) := by
    have hy2 : y ^ 2 ≤ y := by nlinarith
    have hexp : (m - 2) * (y - y ^ 3 / 6) = Real.pi - 2 * y - (m - 2) * y ^ 3 / 6 := by
      have : (m - 2) * (y - y ^ 3 / 6) = y * m - 2 * y - (m - 2) * y ^ 3 / 6 := by ring
      rw [this, hym]
    rw [hexp]
    have : (m - 2) * y ^ 3 ≤ m * y ^ 3 := by nlinarith [pow_pos hypos 3]
    have h3 : m * y ^ 3 = Real.pi * y ^ 2 := by
      have : m * y ^ 3 = (y * m) * y ^ 2 := by ring
      rw [this, hym]
    have h4 : Real.pi * y ^ 2 ≤ Real.pi * y := mul_le_mul_of_nonneg_left hy2 Real.pi_pos.le
    have h5 : Real.pi * y ≤ 4 * y := by nlinarith [Real.pi_lt_four]
    nlinarith
  have h3 : 3 * y < η := by
    have : 3 * y * m = 3 * Real.pi := by rw [mul_assoc, hym]
    have hpi := Real.pi_lt_four
    by_contra hc
    push Not at hc
    have : η * m ≤ 3 * y * m := mul_le_mul_of_nonneg_right hc hmpos.le
    nlinarith
  linarith

/-- **The first-discovery bound**: some exit is found only at time `1 + π`, or later,
by at most two robots. -/
theorem discovery_bound {k : ℕ} (hk : 0 < k) (hk2 : k ≤ 2) {run : E → Fin k → ℝ → E} {T : ℝ}
    (h : DiscoveryFamily k run T) : 1 + Real.pi ≤ T := by
  by_contra hT
  push Not at hT
  obtain ⟨M, hM, hlt⟩ := exists_grid (η := 1 + Real.pi - T) (by linarith)
  have := grid_bound hk hk2 h hM
  linarith

end MobilityMatters.Survey.EvacuationRows.Discovery
