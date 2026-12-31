module

public import MobilityMatters.Survey.EvacuationDiskWirelessLower.Grid
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-!
# The two-robot wireless disk lower bound, for any family of runs

Czyzowicz, Gąsieniec, Gorry, Kranakis, Martin, Pająk (2014), Theorem 4 (via
Lemma 6 with `k = 2`, `x = 2π/3`): every evacuation algorithm for two robots
with wireless communication from the centre of the unit disk needs time at
least `1 + 2π/3 + √3`.

The source proves Lemma 5 with the Lebesgue measure of the explored part of the
boundary. Here the measure argument is replaced by a finite one:

* `3N` equally spaced exits form `N` inscribed equilateral triangles;
* let `F l` be the first time an exit at grid point `l` is reached in its own
  run; the run of the exit found last agrees with every other run up to that
  run's first hit (`agree_first`), so in one run every point with `F ≤ 1 + x` is
  visited by time `1 + x`, and the packing bound `counting_bound` limits their
  number;
* if `(N - 1) · 2 sin (π/3N) > x`, some triangle has two vertices `A`, `B` with
  `F > 1 + x`; the robot that reaches the earlier of them must still walk the
  chord `√3` to the other (`adversary`), so `T > 1 + x + √3`;
* letting `N → ∞` gives every `x < 2π/3`.

The runs are indexed by the exit. The only assumptions are the start at the
centre, unit speed, agreement of two runs while neither exit has been reached
(the causal reading of wireless communication) and evacuation by `T`.
-/

namespace MobilityMatters.Survey.EvacuationDisk.WirelessLower

open MobilityMatters.Search
open MobilityMatters.Survey.EvacuationDisk

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "S1" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1

/-- The hypotheses on a family of runs indexed by the exit. -/
structure RunFamily (k : ℕ) (run : E → Fin k → ℝ → E) (T : ℝ) : Prop where
  start : ∀ p ∈ S1, ∀ i, run p i 0 = 0
  speed : ∀ p ∈ S1, ∀ i, SpeedBounded 1 (run p i)
  agree : ∀ p q, p ∈ S1 → q ∈ S1 → ∀ s, 0 ≤ s →
    (∀ j u, 0 ≤ u → u ≤ s → run p j u ≠ p) →
    (∀ j u, 0 ≤ u → u ≤ s → run q j u ≠ q) → ∀ i, run p i s = run q i s
  solve : ∀ p ∈ S1, ∀ i, ∃ t, 0 ≤ t ∧ t ≤ T ∧ run p i t = p

/-- The finite core: for `N ≥ 2` and `0 ≤ x < (N-1)·2 sin(π/3N)`, the deadline
exceeds `1 + x + √3`. -/
theorem key {k : ℕ} (hk : 0 < k) (hk2 : k ≤ 2) {run : E → Fin k → ℝ → E} {T : ℝ}
    (h : RunFamily k run T) {N : ℕ} (hN : 2 ≤ N) {x : ℝ} (hx : 0 ≤ x)
    (hsmall : x < ((N : ℝ) - 1) * (2 * Real.sin (Real.pi / ((3 * N : ℕ) : ℝ)))) :
    1 + x + Real.sqrt 3 < T := by
  classical
  set M : ℕ := 3 * N with hMdef
  let pt : ℕ → E := gridPt M
  have hpt : ∀ l, pt l ∈ S1 := fun l => gridPt_mem M l
  -- first hits
  have hex : ∀ l, ∃ F : ℝ, 0 ≤ F ∧ (∃ i, run (pt l) i F = pt l) ∧
      ∀ i t, 0 ≤ t → run (pt l) i t = pt l → F ≤ t := fun l =>
    team_hit_spec hk (h.speed _ (hpt l)) (fun i => by
      obtain ⟨t, ht0, -, ht⟩ := h.solve _ (hpt l) i
      exact ⟨t, ht0, ht⟩)
  choose F hF0 hFhit hFmin using hex
  have hF1 : ∀ l, 1 ≤ F l := by
    intro l
    obtain ⟨i, hi⟩ := hFhit l
    exact one_le_of_hit (h.start _ (hpt l) i) (h.speed _ (hpt l) i) (hpt l) (hF0 l) hi
  -- agreement up to the earlier first hit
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
  -- the adversary step
  have adversary : ∀ l l', F l ≤ F l' → F l + dist (pt l) (pt l') ≤ T := by
    intro l l' hle
    obtain ⟨i, hi⟩ := hFhit l
    have hag := agree_first l l' hle i
    rw [hi] at hag
    obtain ⟨t, ht0, htT, ht⟩ := h.solve _ (hpt l') i
    have hFt : F l' ≤ t := hFmin l' i t ht0 ht
    have hsp := h.speed _ (hpt l') i (F l) t (hF0 l) (by linarith)
    rw [← hag, ht, one_mul] at hsp
    linarith
  have hNpos : 0 < N := by omega
  have hM2 : 2 ≤ M := by omega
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
  let G := (Finset.range M).filter (fun l => F l ≤ 1 + x)
  let U := (Finset.range M).filter (fun l => ¬ F l ≤ 1 + x)
  have hGU : G.card + U.card = M := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_range]
  -- counting
  have hcount : (G.card : ℝ) * d ≤ (k : ℝ) * (x + d) := by
    by_cases hGe : G = ∅
    · rw [hGe, Finset.card_empty, Nat.cast_zero, zero_mul]
      exact mul_nonneg (Nat.cast_nonneg k) (by linarith)
    have hGne : G.Nonempty := Finset.nonempty_iff_ne_empty.mpr hGe
    let toExit : ℕ → Exit := fun l => ⟨pt l, hpt l⟩
    let P : Finset Exit := G.image toExit
    have hinj : Set.InjOn toExit G := by
      intro a ha b hb hab
      by_contra hne
      have ha' := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
      have hb' := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
      have hs := gridPt_sep hM2 ha' hb' hne
      have : pt a = pt b := congrArg Exit.pos hab
      change gridPt M a = gridPt M b at this
      rw [this, dist_self] at hs
      linarith
    have hPcard : P.card = G.card := Finset.card_image_of_injOn hinj
    have hb := counting_bound (by omega) (run (pt q)) (h.start _ (hpt q))
      (h.speed _ (hpt q)) P (hGne.image _) d hdpos
      (by
        intro e₁ he₁ e₂ he₂ hne
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he₁
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp he₂
        have hab : a ≠ b := fun h' => hne (by rw [h'])
        exact gridPt_sep hM2 (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
          (Finset.mem_range.mp (Finset.mem_filter.mp hb).1) hab)
      (1 + x) (by linarith)
      (by
        intro e he
        obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp he
        have hlM := (Finset.mem_filter.mp hl).1
        have hlx := (Finset.mem_filter.mp hl).2
        obtain ⟨i, hi⟩ := hFhit l
        have hag := agree_first l q (hqmax l hlM) i
        rw [hi] at hag
        exact ⟨i, F l, hF0 l, hlx, hag.symm⟩)
    rw [hPcard] at hb
    have : (1 + x) - 1 + d = x + d := by ring
    rw [this] at hb
    exact hb
  -- pigeonhole on the triangles
  by_cases hU : N < U.card
  · obtain ⟨l₁, h₁, l₂, h₂, hne, hmod⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := U) (t := Finset.range N)
        (by rw [Finset.card_range]; exact hU)
        (f := fun l => l % N) (by
          intro l _
          exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt _ hNpos)))
    have h₁M := Finset.mem_range.mp (Finset.mem_filter.mp h₁).1
    have h₂M := Finset.mem_range.mp (Finset.mem_filter.mp h₂).1
    have h₁x : 1 + x < F l₁ := lt_of_not_ge (Finset.mem_filter.mp h₁).2
    have h₂x : 1 + x < F l₂ := lt_of_not_ge (Finset.mem_filter.mp h₂).2
    have htri := gridPt_triangle hNpos h₁M h₂M hne hmod
    rcases le_total (F l₁) (F l₂) with hle | hle
    · have := adversary l₁ l₂ hle
      change F l₁ + dist (gridPt M l₁) (gridPt M l₂) ≤ T at this
      rw [htri] at this
      linarith
    · have := adversary l₂ l₁ hle
      change F l₂ + dist (gridPt M l₂) (gridPt M l₁) ≤ T at this
      rw [dist_comm, htri] at this
      linarith
  · exfalso
    push Not at hU
    have hG : 2 * N ≤ G.card := by omega
    have hGr : (2 * (N : ℝ)) ≤ G.card := by exact_mod_cast hG
    have hkr : (k : ℝ) ≤ 2 := by exact_mod_cast hk2
    have h1 : 2 * (N : ℝ) * d ≤ 2 * (x + d) := by
      calc 2 * (N : ℝ) * d ≤ G.card * d := by nlinarith
        _ ≤ k * (x + d) := hcount
        _ ≤ 2 * (x + d) := by nlinarith
    have : ((N : ℝ) - 1) * d ≤ x := by nlinarith
    rw [hd, hMdef] at this
    linarith

/-- For every `η > 0` some grid makes `(N-1)·2 sin(π/3N)` exceed `2π/3 - η`. -/
theorem exists_grid {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, 2 ≤ N ∧ 2 * Real.pi / 3 - η <
      ((N : ℝ) - 1) * (2 * Real.sin (Real.pi / ((3 * N : ℕ) : ℝ))) := by
  refine ⟨⌈3 / η⌉₊ + 2, by omega, ?_⟩
  set N : ℕ := ⌈3 / η⌉₊ + 2
  set n : ℝ := (N : ℝ) with hn
  have hceil : 3 / η ≤ (⌈3 / η⌉₊ : ℝ) := Nat.le_ceil _
  have hNdef : (N : ℝ) = (⌈3 / η⌉₊ : ℝ) + 2 := by simp [N]
  have hn2 : 3 / η + 2 ≤ n := by rw [hn, hNdef]; linarith
  have h3η : 0 ≤ 3 / η := by positivity
  have hn1 : (2 : ℝ) ≤ n := by linarith
  have hnη : 3 ≤ n * η := by
    have := (div_le_iff₀ hη).mp (by linarith : 3 / η ≤ n)
    linarith
  have hcast : ((3 * N : ℕ) : ℝ) = 3 * n := by rw [hn]; push_cast; ring
  rw [hcast]
  set a : ℝ := Real.pi / (3 * n) with ha
  have hpi := Real.pi_gt_three
  have hpi2 := Real.pi_lt_d2
  have hnpos : 0 < n := by linarith
  have ha0 : 0 < a := by positivity
  have ha1 : a ≤ 1 := by
    rw [ha, div_le_one (by positivity)]; linarith
  have hsin := Real.sin_gt_sub_cube ha0
  have han : a * (3 * n) = Real.pi := by rw [ha]; field_simp
  -- (n - 1) · 2 (a - a³/4) ≥ 2π/3 - (2a + n a³ / 2)
  have hlow : ((n - 1) * (2 * Real.sin a)) ≥ 2 * Real.pi / 3 - 2 * a - n * a ^ 3 / 2 := by
    have : (n - 1) * (2 * Real.sin a) ≥ (n - 1) * (2 * (a - a ^ 3 / 6)) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith); linarith
    nlinarith [pow_pos ha0 3]
  -- the loss is below `η`
  have h2a : 2 * a * n ≤ 2.2 := by nlinarith
  have hna3 : n * a ^ 3 / 2 * n ≤ 0.6 := by
    have : a * n ≤ 1.1 := by nlinarith
    have ha3 : a ≤ 1.1 / 2 := by nlinarith
    have han0 : 0 ≤ a * n := by positivity
    have hsq : (a * n) ^ 2 ≤ 1.21 := by nlinarith
    have heq : n * a ^ 3 / 2 * n = (a * n) ^ 2 * a / 2 := by ring
    rw [heq]
    nlinarith
  have hloss : (2 * a + n * a ^ 3 / 2) * n < n * η := by nlinarith
  have hloss' : 2 * a + n * a ^ 3 / 2 < η := by
    by_contra hc; push Not at hc; nlinarith
  linarith

/-- **Czyzowicz et al. 2014, Theorem 4**, for any family of runs of at most two
robots: the deadline is at least `1 + 2π/3 + √3`. -/
theorem lower_bound {k : ℕ} (hk : 0 < k) (hk2 : k ≤ 2) {run : E → Fin k → ℝ → E} {T : ℝ}
    (h : RunFamily k run T) : 1 + 2 * Real.pi / 3 + Real.sqrt 3 ≤ T := by
  by_contra hT
  push Not at hT
  set B := 1 + 2 * Real.pi / 3 + Real.sqrt 3 with hB
  set η : ℝ := min ((B - T) / 2) 1 with hη
  have hηpos : 0 < η := lt_min (by linarith) one_pos
  have hη1 : η ≤ 1 := min_le_right _ _
  have hηB : η ≤ (B - T) / 2 := min_le_left _ _
  obtain ⟨N, hN, hlt⟩ := exists_grid hηpos
  have hx0 : 0 ≤ 2 * Real.pi / 3 - η := by linarith [Real.pi_gt_three]
  have := key hk hk2 h hN hx0 hlt
  rw [hB] at hηB
  linarith

end MobilityMatters.Survey.EvacuationDisk.WirelessLower
