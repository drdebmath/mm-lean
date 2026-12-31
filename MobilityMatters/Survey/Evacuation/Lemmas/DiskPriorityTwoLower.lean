module

public import MobilityMatters.Search.Domains
public import MobilityMatters.Survey.EvacuationDiskWirelessLower.Grid
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-!
# Priority evacuation with two servants: the lower bound 3.6306, for any family of runs

Lemma file of hub task 429 (`evacuation` / `disk_priority_two`), split for the lower row
`obligation_lb_Czyzowicz2018GodSaveQueen_disk_priority_two_0` (`RNeeds … 3.6306`).

Source: [Czyzowicz2018GodSaveQueen] (arXiv 1804.06011, `papers/Czyzowicz2018GodSaveQueen.arxiv.pdf`),
§4.2-4.3, Lemmas 4.4, 4.5 and Theorem 4.6 (PDF p. 23-27): for `n = 2` servants the queen cannot be
evacuated in time less than `T₂ ≈ 3.6307`.

The statement is over an abstract family of runs indexed by the exit `p` on the unit circle, as in
`EvacuationDiskWirelessLower/Abstract.lean` (`RunFamily`), with one change: only the queen `q` must
reach the exit (priority evacuation). The hypotheses: every robot starts at the centre, moves at
speed at most `1` and stays in the closed unit disk; two runs agree up to a time `s` at which no robot
has reached the exit of either run (the causal reading of wireless communication); the queen reaches
the exit `p` by `T` in the run of `p`. The source's servants cannot receive; here every robot may react
to the news. The source's argument (the queen must stay within `T - t` of every unexplored point, and
the explored length is bounded) does not use reception, so it should transfer; if not, post a
counterexample and give up as blocked. The row file proves the generated row from this lemma.

## Proof (finite version of the source's measure argument)

`M = 10⁷` equally spaced grid points; `F l` is the first time some robot reaches grid point `l` in its
own run, `who l` that robot. The run `R` of the point found last agrees with the run of every point
`l` up to `F l` (`agree`), so in `R` robot `who l` is at point `l` at time `F l`, and the queen of `R`
is within `T - s` of every point with `F l ≥ s` (it must still reach it by `T`). Then, with
`τ = 1.7815`, `δ = 10⁻⁵` (Lemma 4.9 of the source):

* the queen finds no grid point at a time `s ≥ τ`: at the first such `s`, every point farther than
  `T - s` from her was found before `s`; there are at least `2βM/π - 1` of them (`far_count`, the arc
  `4 arccos ((T-s)/2) ≥ 4β` of Lemma 4.4), the servants found at most `2(s - 1 + d)/d`, and the queen
  none if `s ≤ (T+1)/2` (they would be within `s - 1 ≤ T - s`), at most `(τ - 1 + d)/d` otherwise;
  `β = (s-1)/2 + δ`, resp. `(s-1)/2 + (τ-1)/4 + δ`, and `T - s < 2 cos β` follows from one
  evaluation of the cosine (`cos_lb`, Taylor order 8) and the monotonicity of `s/2 + cos (s/2 + c)`
  (`cos_half_mono`), the role of Lemmas 4.5 and 4.8;
* so (Lemma 4.7) `M d ≤ (τ - 1 + d) + 2 (T - 1 + d)`, false for `T < 3.6306` since `M d ≈ 2π`.

The hypothesis `inDisk` is not needed. Reception plays no role (audit caveat N2): the argument only
uses the positions of the robots in the common run `R`, whatever they react to.

| source | Lean | status |
|---|---|---|
| Lemma 4.4 (arc outside a disk of radius `r`) | `far_count` (grid count of the far arc) | PROVED (grid form) |
| Lemmas 4.5, 4.8 (monotonicity) | `cos_half_mono` | PROVED |
| Lemma 4.7 (the queen must explore) | final count in `queen_lower` | PROVED (grid form) |
| Lemma 4.9 (the queen cannot explore after `τ`) | `hnoq` in `queen_lower` | PROVED (grid form) |
| Theorem 4.6 (`n = 2`, `T₂ ≈ 3.6307`), stated as `3.6306 ≤ T` | `queen_lower` | PROVED |
-/

namespace MobilityMatters.Survey.Evacuation.LemmasDiskPriorityTwo

open MobilityMatters.Search

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "S1" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1

open Complex Finset in
/-- Taylor bound of order 8 for the complex cosine (as `Complex.cos_bound`, four more terms). -/
theorem ccos_bound8 {x : ℂ} (hx : ‖x‖ ≤ 1) :
    ‖cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720)‖ ≤ ‖x‖ ^ 8 * (9 / 322560) :=
  calc
    ‖cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720)‖ =
        ‖(exp (-x * I) - ∑ m ∈ range 8, (-x * I) ^ m / m.factorial) / 2 +
         (exp (x * I) - ∑ m ∈ range 8, (x * I) ^ m / m.factorial) / 2‖ := by
      simp [cos, field, Finset.sum_range_succ, Nat.factorial]
      grind [I_sq, two_ne_zero]
    _ ≤ ‖exp (-x * I) - ∑ m ∈ range 8, (-x * I) ^ m / m.factorial‖ / 2 +
        ‖exp (x * I) - ∑ m ∈ range 8, (x * I) ^ m / m.factorial‖ / 2 := by
      grw [norm_add_le]
      simp
    _ ≤ ‖-x * I‖ ^ 8 * (Nat.succ 8 * (Nat.factorial 8 * (8 : ℕ) : ℝ)⁻¹) / 2 +
        ‖x * I‖ ^ 8 * (Nat.succ 8 * (Nat.factorial 8 * (8 : ℕ) : ℝ)⁻¹) / 2 := by
      grw [exp_bound (by simpa) (by simp), exp_bound (by simpa) (by simp)]
    _ ≤ ‖x‖ ^ 8 * (9 / 322560) := by norm_num [Nat.factorial]

/-- A lower bound for the real cosine on `[-1, 1]`, accurate to `|x|⁸ · 9/322560`. -/
theorem cos_lb {x : ℝ} (hx : |x| ≤ 1) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 - |x| ^ 8 * (9 / 322560) ≤ Real.cos x := by
  have h : |Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720)| ≤ |x| ^ 8 * (9 / 322560) := by
    have := ccos_bound8 (x := (x : ℂ)) (by simpa)
    rw [← Complex.ofReal_cos] at this
    have e : ((Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720) : ℝ) : ℂ) =
        ((Real.cos x : ℝ) : ℂ) - (1 - (x : ℂ) ^ 2 / 2 + (x : ℂ) ^ 4 / 24 - (x : ℂ) ^ 6 / 720) := by
      push_cast; ring
    rw [← e, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs] at this
    exact this
  linarith [(abs_le.mp h).1]

/-- `s ↦ cos (s/2 + c) + s/2` is nondecreasing (the cosine is `1`-Lipschitz). -/
theorem cos_half_mono {a b : ℝ} (hab : a ≤ b) (c : ℝ) :
    Real.cos (a / 2 + c) + a / 2 ≤ Real.cos (b / 2 + c) + b / 2 := by
  have h := Real.cos_sub_cos (a / 2 + c) (b / 2 + c)
  have h1 : |Real.sin ((a / 2 + c + (b / 2 + c)) / 2)| ≤ 1 := Real.abs_sin_le_one _
  have h2 : |Real.sin ((a / 2 + c - (b / 2 + c)) / 2)| ≤ |(a / 2 + c - (b / 2 + c)) / 2| :=
    Real.abs_sin_le_abs
  have h3 : |(a / 2 + c - (b / 2 + c)) / 2| = (b - a) / 4 := by
    rw [abs_of_nonpos (by linarith)]; ring
  rw [h3] at h2
  have h4 : |Real.cos (a / 2 + c) - Real.cos (b / 2 + c)| ≤ (b - a) / 2 := by
    rw [h, abs_mul, abs_mul]
    have : |(-2 : ℝ)| = 2 := by norm_num
    rw [this]
    have h5 := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
    nlinarith [abs_nonneg (Real.sin ((a / 2 + c + (b / 2 + c)) / 2)),
      abs_nonneg (Real.sin ((a / 2 + c - (b / 2 + c)) / 2))]
  linarith [(abs_le.mp h4).2]

/-- The first time some robot of a team reaches `p`, when at least one robot does. -/
theorem first_hit {k : ℕ} {γ : Fin k → ℝ → E} {p : E} (hspeed : ∀ i, SpeedBounded 1 (γ i))
    (q : Fin k) (hq : ∃ t, 0 ≤ t ∧ γ q t = p) :
    ∃ F : ℝ, 0 ≤ F ∧ (∃ i, γ i F = p) ∧ ∀ i t, 0 ≤ t → γ i t = p → F ≤ t := by
  classical
  have hS : ∀ i, ∃ a : ℝ, (∃ t, 0 ≤ t ∧ γ i t = p) →
      (0 ≤ a ∧ γ i a = p ∧ ∀ t, 0 ≤ t → γ i t = p → a ≤ t) := by
    intro i
    by_cases h : ∃ t, 0 ≤ t ∧ γ i t = p
    · obtain ⟨a, ha⟩ := EvacuationDisk.WirelessLower.hit_spec (hspeed i) h
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose a ha using hS
  let S := Finset.univ.filter (fun i => ∃ t, 0 ≤ t ∧ γ i t = p)
  have hne : S.Nonempty := ⟨q, by simp [S, hq]⟩
  obtain ⟨i₀, hi₀S, hi₀⟩ := Finset.exists_mem_eq_inf' hne a
  have hi₀' := (ha i₀ (Finset.mem_filter.mp hi₀S).2)
  refine ⟨S.inf' hne a, ?_, ⟨i₀, ?_⟩, ?_⟩
  · rw [hi₀]; exact hi₀'.1
  · rw [hi₀]; exact hi₀'.2.1
  · intro i t ht0 ht
    have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, t, ht0, ht⟩
    exact le_trans (Finset.inf'_le a hiS) ((ha i ⟨t, ht0, ht⟩).2.2 t ht0 ht)

/-- One robot reaches at most `(t₀ - 1 + d)/d` points of the `M`-grid by time `t₀`. -/
theorem count_one {γ : ℝ → E} (hstart : γ 0 = 0) (hspeed : SpeedBounded 1 γ) {M : ℕ}
    (hM : 2 ≤ M) (L : Finset ℕ) (hL : ∀ l ∈ L, l < M) {t₀ : ℝ} (ht₀ : 1 ≤ t₀)
    (hvis : ∀ l ∈ L, ∃ t, 0 ≤ t ∧ t ≤ t₀ ∧ γ t = EvacuationDisk.WirelessLower.gridPt M l) :
    (L.card : ℝ) * (2 * Real.sin (Real.pi / M)) ≤ t₀ - 1 + 2 * Real.sin (Real.pi / M) := by
  classical
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hdpos : 0 < 2 * Real.sin (Real.pi / M) := by
    have : Real.pi / (M : ℝ) < Real.pi := by
      rw [div_lt_iff₀ hMpos]; nlinarith [Real.pi_pos]
    have := Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hMpos) this
    linarith
  rcases L.eq_empty_or_nonempty with hLe | hLne
  · rw [hLe, Finset.card_empty, Nat.cast_zero, zero_mul]; linarith
  let toExit : ℕ → EvacuationDisk.Exit := fun l =>
    ⟨EvacuationDisk.WirelessLower.gridPt M l, EvacuationDisk.WirelessLower.gridPt_mem M l⟩
  let P : Finset EvacuationDisk.Exit := L.image toExit
  have hinj : Set.InjOn toExit L := by
    intro a ha b hb hab
    by_contra hne
    have hs := EvacuationDisk.WirelessLower.gridPt_sep hM (hL a ha) (hL b hb) hne
    have : EvacuationDisk.WirelessLower.gridPt M a = EvacuationDisk.WirelessLower.gridPt M b :=
      congrArg EvacuationDisk.Exit.pos hab
    rw [this, dist_self] at hs
    linarith
  have hPcard : P.card = L.card := Finset.card_image_of_injOn hinj
  have hb := EvacuationDisk.counting_bound (k := 1) le_rfl (fun _ => γ) (fun _ => hstart)
    (fun _ => hspeed) P (hLne.image _) _ hdpos
    (by
      intro e₁ he₁ e₂ he₂ hne
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he₁
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp he₂
      have hab : a ≠ b := fun h' => hne (by rw [h'])
      exact EvacuationDisk.WirelessLower.gridPt_sep hM (hL a ha) (hL b hb) hab)
    t₀ ht₀
    (by
      intro e he
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨t, ht0, ht1, ht⟩ := hvis l hl
      exact ⟨0, t, ht0, ht1, ht⟩)
  rw [hPcard] at hb
  simpa using hb

/-- Two robots (all but `q` of three) reach at most `2 (t₀ - 1 + d)/d` grid points by `t₀`. -/
theorem count_two {R : Fin 3 → ℝ → E} (hstart : ∀ i, R i 0 = 0)
    (hspeed : ∀ i, SpeedBounded 1 (R i)) {M : ℕ} (hM : 2 ≤ M) (L : Finset ℕ)
    (hL : ∀ l ∈ L, l < M) (who : ℕ → Fin 3) (q : Fin 3) (hwho : ∀ l ∈ L, who l ≠ q)
    {t₀ : ℝ} (ht₀ : 1 ≤ t₀)
    (hvis : ∀ l ∈ L, ∃ t, 0 ≤ t ∧ t ≤ t₀ ∧ R (who l) t = EvacuationDisk.WirelessLower.gridPt M l) :
    (L.card : ℝ) * (2 * Real.sin (Real.pi / M)) ≤
      2 * (t₀ - 1 + 2 * Real.sin (Real.pi / M)) := by
  classical
  have hcard := Finset.card_eq_sum_card_fiberwise (f := who) (s := L)
    (t := Finset.univ.erase q) (fun l hl => Finset.mem_erase.mpr ⟨hwho l hl, Finset.mem_univ _⟩)
  rw [hcard]
  push_cast
  rw [Finset.sum_mul]
  calc ∑ i ∈ Finset.univ.erase q, ((L.filter (fun l => who l = i)).card : ℝ) *
          (2 * Real.sin (Real.pi / M))
      ≤ ∑ _i ∈ Finset.univ.erase q, (t₀ - 1 + 2 * Real.sin (Real.pi / M)) := by
        apply Finset.sum_le_sum
        intro i _
        apply count_one (hstart i) (hspeed i) hM _
          (fun l hl => hL l (Finset.mem_filter.mp hl).1) ht₀
        intro l hl
        obtain ⟨hlL, hli⟩ := Finset.mem_filter.mp hl
        rw [← hli]; exact hvis l hlL
    _ = 2 * (t₀ - 1 + 2 * Real.sin (Real.pi / M)) := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          Fintype.card_fin]
        norm_num; ring

/-- At least `2βM/π - 1` points of the `M`-grid are farther than `r` from a grid point when
`r < 2 cos β` and `0 ≤ β < π/2`: the arc of angular width `4β` opposite to it. -/
theorem far_count {M m : ℕ} (hM : 2 ≤ M) {β r : ℝ} (hβ0 : 0 ≤ β)
    (hβ : β < Real.pi / 2) (hr : r < 2 * Real.cos β) :
    2 * β * M / Real.pi - 1 ≤ (((Finset.range M).filter (fun l =>
      r < dist (EvacuationDisk.WirelessLower.gridPt M l)
        (EvacuationDisk.WirelessLower.gridPt M m))).card : ℝ) := by
  classical
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hpi := Real.pi_pos
  set a : ℕ := ⌈(1 / 2 - β / Real.pi) * M⌉₊ with ha
  set b : ℕ := ⌊(1 / 2 + β / Real.pi) * M⌋₊ with hb
  have hβpi : β / Real.pi < 1 / 2 := by
    rw [div_lt_iff₀ hpi]; linarith
  have hβpi0 : 0 ≤ β / Real.pi := div_nonneg hβ0 hpi.le
  have ha0 : 0 ≤ (1 / 2 - β / Real.pi) * M := mul_nonneg (by linarith) hMpos.le
  have haU : (a : ℝ) < (1 / 2 - β / Real.pi) * M + 1 := Nat.ceil_lt_add_one ha0
  have haL : (1 / 2 - β / Real.pi) * M ≤ a := Nat.le_ceil _
  have hbU : (b : ℝ) ≤ (1 / 2 + β / Real.pi) * M :=
    Nat.floor_le (mul_nonneg (by linarith) hMpos.le)
  have hbL : (1 / 2 + β / Real.pi) * M < b + 1 := Nat.lt_floor_add_one _
  have hbM : b < M := by
    have : (b : ℝ) < M := by nlinarith
    exact_mod_cast this
  -- the map `j ↦ (m + j) % M` sends `[a, b]` into the far points
  let f : ℕ → ℕ := fun j => (m + j) % M
  have hinj : Set.InjOn f (Finset.Icc a b) := by
    intro j hj j' hj' hjj
    have hj1 : j < M := lt_of_le_of_lt (Finset.mem_Icc.mp hj).2 hbM
    have hj2 : j' < M := lt_of_le_of_lt (Finset.mem_Icc.mp hj').2 hbM
    have hmod : j ≡ j' [MOD M] := Nat.ModEq.add_left_cancel' m hjj
    unfold Nat.ModEq at hmod
    rwa [Nat.mod_eq_of_lt hj1, Nat.mod_eq_of_lt hj2] at hmod
  have hsub : (Finset.Icc a b).image f ⊆ (Finset.range M).filter (fun l =>
      r < dist (EvacuationDisk.WirelessLower.gridPt M l)
        (EvacuationDisk.WirelessLower.gridPt M m)) := by
    intro l hl
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨hja, hjb⟩ := Finset.mem_Icc.mp hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩
    -- the distance is `2 sin (π j / M)`
    set θ : ℝ := Real.pi * j / M with hθ
    have hsq := EvacuationDisk.dist_circlePoint_sq (2 * Real.pi * (((m + j) % M : ℕ) : ℝ) / M)
      (2 * Real.pi * (m : ℝ) / M)
    have hdecomp : (((m + j) % M : ℕ) : ℝ) = (m : ℝ) + j - M * (((m + j) / M : ℕ) : ℝ) := by
      have := Nat.mod_add_div (m + j) M
      have h' : (((m + j) % M : ℕ) : ℝ) + M * (((m + j) / M : ℕ) : ℝ) = (m : ℝ) + j := by
        exact_mod_cast this
      linarith
    have harg : 2 * Real.pi * (((m + j) % M : ℕ) : ℝ) / M - 2 * Real.pi * (m : ℝ) / M =
        2 * θ - (((m + j) / M : ℕ) : ℝ) * (2 * Real.pi) := by
      rw [hdecomp, hθ]; field_simp; ring
    rw [harg, Real.cos_sub_nat_mul_two_pi,
      EvacuationDisk.WirelessLower.two_sub_two_cos_two_mul] at hsq
    have hθ1 : Real.pi / 2 - β ≤ θ := by
      have : (1 / 2 - β / Real.pi) * M ≤ j := le_trans haL (by exact_mod_cast hja)
      rw [hθ, le_div_iff₀ hMpos]
      have e : (Real.pi / 2 - β) * M = Real.pi * ((1 / 2 - β / Real.pi) * M) := by
        field_simp
      rw [e]; exact mul_le_mul_of_nonneg_left this hpi.le
    have hθ2 : θ ≤ Real.pi - (Real.pi / 2 - β) := by
      have : (j : ℝ) ≤ (1 / 2 + β / Real.pi) * M := le_trans (by exact_mod_cast hjb) hbU
      rw [hθ, div_le_iff₀ hMpos]
      have e : (Real.pi - (Real.pi / 2 - β)) * M = Real.pi * ((1 / 2 + β / Real.pi) * M) := by
        field_simp; ring
      rw [e]; exact mul_le_mul_of_nonneg_left this hpi.le
    have hs := EvacuationDisk.WirelessLower.sin_ge_of_mem (a := Real.pi / 2 - β) (θ := θ)
      (by linarith) (by linarith) hθ1 hθ2
    rw [Real.sin_pi_div_two_sub] at hs
    have hcos0 : 0 ≤ Real.cos β := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hβ.le⟩
    have hd0 : 0 ≤ dist (EvacuationDisk.WirelessLower.gridPt M ((m + j) % M))
        (EvacuationDisk.WirelessLower.gridPt M m) := dist_nonneg
    have hsq' : (2 * Real.cos β) ^ 2 ≤ dist (EvacuationDisk.WirelessLower.gridPt M ((m + j) % M))
        (EvacuationDisk.WirelessLower.gridPt M m) ^ 2 := by
      unfold EvacuationDisk.WirelessLower.gridPt; rw [hsq]; nlinarith
    have : 2 * Real.cos β ≤ dist (EvacuationDisk.WirelessLower.gridPt M ((m + j) % M))
        (EvacuationDisk.WirelessLower.gridPt M m) := by nlinarith
    linarith
  set FS := (Finset.range M).filter (fun l =>
      r < dist (EvacuationDisk.WirelessLower.gridPt M l)
        (EvacuationDisk.WirelessLower.gridPt M m)) with hFS
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, Nat.card_Icc] at hcard
  have hc : ((b + 1 - a : ℕ) : ℝ) ≥ (b : ℝ) + 1 - a := by
    rcases le_or_gt a (b + 1) with h | h
    · rw [Nat.cast_sub h]; push_cast; ring_nf; rfl
    · rw [Nat.sub_eq_zero_of_le h.le]
      have : ((b + 1 : ℕ) : ℝ) < a := by exact_mod_cast h
      push_cast at this; simp; linarith
  have hc2 : ((b + 1 - a : ℕ) : ℝ) ≤ (FS.card : ℝ) := by exact_mod_cast hcard
  have e : 2 * β * M / Real.pi = (β / Real.pi) * M * 2 := by ring
  rw [e]
  nlinarith

/-- `(2βM/π - 1) · 2 sin (π/M) ≥ 4β - β (π/M)² - 2 sin (π/M)`: the grid count in arc length. -/
theorem grid_mul {M : ℕ} (hM : 2 ≤ M) {β : ℝ} (hβ : 0 ≤ β) :
    4 * β - β * (Real.pi / M) ^ 2 - 2 * Real.sin (Real.pi / M) ≤
      (2 * β * M / Real.pi - 1) * (2 * Real.sin (Real.pi / M)) := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hpi := Real.pi_pos
  set ρ := Real.pi / M with hρ
  have hρ0 : 0 < ρ := div_pos hpi hMpos
  have hs := Real.sin_gt_sub_cube hρ0
  have hk : 0 ≤ 2 * β * M / Real.pi := by positivity
  have hkρ : 2 * β * M / Real.pi * ρ = 2 * β := by rw [hρ]; field_simp
  have : 2 * β * M / Real.pi * (2 * (ρ - ρ ^ 3 / 6)) = 4 * β - 2 / 3 * (β * ρ ^ 2) := by
    have e : 2 * β * M / Real.pi * (2 * (ρ - ρ ^ 3 / 6)) =
        (2 * β * M / Real.pi * ρ) * (2 - ρ ^ 2 / 3) := by ring
    rw [e, hkρ]; ring
  have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs.le (by norm_num : (0:ℝ) ≤ 2)) hk
  have h3 : 0 ≤ β * ρ ^ 2 := by positivity
  nlinarith

/-- **[Czyzowicz2018GodSaveQueen] Theorem 4.6** (`n = 2`): in every family of causal unit-speed runs
of three robots from the centre in which the queen `q` reaches every exit `p` by `T`, `T ≥ 3.6306`. -/
theorem queen_lower {run : E → Fin 3 → ℝ → E} {q : Fin 3} {T : ℝ}
    (start : ∀ p ∈ S1, ∀ i, run p i 0 = 0)
    (speed : ∀ p ∈ S1, ∀ i, SpeedBounded 1 (run p i))
    (inDisk : ∀ p ∈ S1, ∀ i t, 0 ≤ t → run p i t ∈ Metric.closedBall (0 : E) 1)
    (agree : ∀ p p', p ∈ S1 → p' ∈ S1 → ∀ s, 0 ≤ s →
      (∀ j u, 0 ≤ u → u ≤ s → run p j u ≠ p) →
      (∀ j u, 0 ≤ u → u ≤ s → run p' j u ≠ p') → ∀ i, run p i s = run p' i s)
    (solve : ∀ p ∈ S1, ∃ t, 0 ≤ t ∧ t ≤ T ∧ run p q t = p) :
    (36306 : ℝ) / 10000 ≤ T := by
  classical
  -- staying in the disk is not needed for the bound
  have _hdisk := inDisk
  by_contra hT
  push Not at hT
  set M : ℕ := 10 ^ 7 with hMdef
  have hM : 2 ≤ M := by norm_num [hMdef]
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  let pt : ℕ → E := EvacuationDisk.WirelessLower.gridPt M
  have hpt : ∀ l, pt l ∈ S1 := fun l => EvacuationDisk.WirelessLower.gridPt_mem M l
  -- first hits of the grid points, each in its own run
  have hex : ∀ l, ∃ F : ℝ, 0 ≤ F ∧ (∃ i, run (pt l) i F = pt l) ∧
      ∀ i t, 0 ≤ t → run (pt l) i t = pt l → F ≤ t := fun l => by
    obtain ⟨t, ht0, -, ht⟩ := solve _ (hpt l)
    exact first_hit (speed _ (hpt l)) q ⟨t, ht0, ht⟩
  choose F hF0 hFhit hFmin using hex
  choose who hwho using hFhit
  have hF1 : ∀ l, 1 ≤ F l := fun l =>
    EvacuationDisk.WirelessLower.one_le_of_hit (start _ (hpt l) (who l))
      (speed _ (hpt l) (who l)) (hpt l) (hF0 l) (hwho l)
  have hFT : ∀ l, F l ≤ T := by
    intro l
    obtain ⟨t, ht0, htT, ht⟩ := solve _ (hpt l)
    linarith [hFmin l q t ht0 ht]
  -- the run of the grid point found last agrees with every run up to that run's first hit
  obtain ⟨lm, -, hlmax⟩ := Finset.exists_max_image (Finset.range M) F
    ⟨0, Finset.mem_range.mpr (by omega)⟩
  set R := run (pt lm) with hR
  have hRstart : ∀ i, R i 0 = 0 := start _ (hpt lm)
  have hRspeed : ∀ i, SpeedBounded 1 (R i) := speed _ (hpt lm)
  have agree_lt : ∀ l, l < M → ∀ i u, 0 ≤ u → u < F l → run (pt l) i u = R i u := by
    intro l hl i u hu0 hu
    apply agree _ _ (hpt l) (hpt lm) u hu0
    · intro j v hv0 hvu hv
      have := hFmin l j v hv0 hv
      linarith
    · intro j v hv0 hvu hv
      have := hFmin lm j v hv0 hv
      have := hlmax l (Finset.mem_range.mpr hl)
      linarith
  have agree_le : ∀ l, l < M → ∀ i u, 0 ≤ u → u ≤ F l → run (pt l) i u = R i u := by
    intro l hl i u hu0 hu
    rcases lt_or_eq_of_le hu with h | h
    · exact agree_lt l hl i u hu0 h
    · rw [h]
      exact EvacuationDisk.WirelessLower.agree_at_limit (speed _ (hpt l) i) (hRspeed i)
        (by linarith [hF1 l]) (fun s hs0 hs => agree_lt l hl i s hs0 hs)
  have hRwho : ∀ l, l < M → R (who l) (F l) = pt l := by
    intro l hl
    rw [← agree_le l hl _ _ (hF0 l) le_rfl]
    exact hwho l
  -- the queen stays within `T - s` of every grid point not yet found at time `s`
  have hA : ∀ l, l < M → ∀ s, 0 ≤ s → s ≤ F l → dist (R q s) (pt l) ≤ T - s := by
    intro l hl s hs0 hs
    obtain ⟨t, ht0, htT, ht⟩ := solve _ (hpt l)
    have hFt := hFmin l q t ht0 ht
    have hsp := speed _ (hpt l) q s t hs0 (by linarith)
    rw [ht, agree_le l hl q s hs0 hs, one_mul] at hsp
    linarith
  -- the constants
  set Tb : ℝ := 36306 / 10000 with hTb
  set τ : ℝ := 3563 / 2000 with hτ
  set δ : ℝ := 1 / 100000 with hδ
  set ρ : ℝ := Real.pi / M with hρ
  set d : ℝ := 2 * Real.sin ρ with hd
  have hpi3 : (314 / 100 : ℝ) < Real.pi := by
    have := Real.pi_gt_d2; norm_num at this ⊢; linarith
  have hpi4 := Real.pi_lt_four
  have hρ0 : 0 < ρ := div_pos Real.pi_pos hMpos
  have hρs : ρ < 1 / 1000000 := by
    rw [hρ, div_lt_iff₀ hMpos, hMdef]; norm_num; linarith
  have hdU : d ≤ 2 * ρ := by rw [hd]; linarith [Real.sin_le hρ0.le]
  have hdL : 2 * (ρ - ρ ^ 3 / 6) < d := by
    rw [hd]; linarith [Real.sin_gt_sub_cube hρ0]
  have hρ2 : ρ ^ 2 < 1 / 1000000 := by nlinarith
  have hρ3 : ρ ^ 3 = ρ * ρ ^ 2 := by ring
  have hρ3' : ρ ^ 3 ≤ ρ * (1 / 1000000) := by
    rw [hρ3]; exact mul_le_mul_of_nonneg_left hρ2.le hρ0.le
  have hd0 : 0 < d := by linarith
  -- the queen finds no grid point at or after `τ`
  have hnoq : ∀ l, l < M → who l = q → F l < τ := by
    by_contra hc
    push Not at hc
    obtain ⟨l0, hl0, hwq0, hτ0⟩ := hc
    set QB := (Finset.range M).filter (fun l => who l = q ∧ τ ≤ F l) with hQBdef
    have hQB : QB.Nonempty := ⟨l0, by simp [QB, hl0, hwq0, hτ0]⟩
    obtain ⟨m, hmQ, hmmin⟩ := Finset.exists_min_image QB F hQB
    obtain ⟨hmM', hwm, hτm⟩ := (by simpa [QB] using hmQ :
      m < M ∧ who m = q ∧ τ ≤ F m)
    have hmM : m < M := hmM'
    set s := F m with hs
    have hsT : s ≤ T := hFT m
    have hRm : R q s = pt m := by rw [← hwm]; exact hRwho m hmM
    set far := (Finset.range M).filter (fun l => Tb - s < dist (pt l) (pt m)) with hfar
    have hfarM : ∀ l ∈ far, l < M := fun l hl =>
      Finset.mem_range.mp (Finset.mem_filter.mp hl).1
    have hfarF : ∀ l ∈ far, F l < s := by
      intro l hl
      obtain ⟨hlM, hld⟩ := Finset.mem_filter.mp hl
      by_contra h
      push Not at h
      have := hA l (Finset.mem_range.mp hlM) s (hF0 m) h
      rw [hRm, dist_comm] at this
      linarith
    set farQ := far.filter (fun l => who l = q) with hfarQ
    set farS := far.filter (fun l => ¬ who l = q) with hfarS
    have hsplit : far.card = farQ.card + farS.card :=
      (Finset.card_filter_add_card_filter_not _).symm
    have hcS : (farS.card : ℝ) * d ≤ 2 * (s - 1 + d) :=
      count_two hRstart hRspeed hM farS (fun l hl => hfarM l (Finset.mem_filter.mp hl).1)
        who q (fun l hl => (Finset.mem_filter.mp hl).2) (hF1 m)
        (fun l hl => ⟨F l, hF0 l, (hfarF l (Finset.mem_filter.mp hl).1).le,
          hRwho l (hfarM l (Finset.mem_filter.mp hl).1)⟩)
    have hcQ : (farQ.card : ℝ) * d ≤ τ - 1 + d := by
      apply count_one (hRstart q) (hRspeed q) hM farQ
        (fun l hl => hfarM l (Finset.mem_filter.mp hl).1) (by norm_num [hτ])
      intro l hl
      obtain ⟨hlf, hwl⟩ := Finset.mem_filter.mp hl
      refine ⟨F l, hF0 l, ?_, ?_⟩
      · by_contra h
        push Not at h
        have hlQB : l ∈ QB := by simp [QB, hfarM l hlf, hwl, h.le]
        have := hmmin l hlQB
        have := hfarF l hlf
        linarith
      · rw [← hwl]; exact hRwho l (hfarM l hlf)
    rcases le_or_gt s ((Tb + 1) / 2) with hs2 | hs2
    · -- before `(T + 1)/2` the queen has found none of the far points
      have hQe : farQ.card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro l hl
        obtain ⟨hlf, hwl⟩ := Finset.mem_filter.mp hl
        obtain ⟨-, hld⟩ := Finset.mem_filter.mp hlf
        have hlt := hfarF l hlf
        have hsp := hRspeed q (F l) s (hF0 l) hlt.le
        have h1 : R q (F l) = pt l := by rw [← hwl]; exact hRwho l (hfarM l hlf)
        rw [h1, hRm, one_mul] at hsp
        have := hF1 l
        rw [hTb] at hld hs2
        linarith
      set β := (s - 1) / 2 + δ with hβ
      have hcos : Tb - s < 2 * Real.cos β := by
        have hmono := cos_half_mono hτm (-1 / 2 + δ)
        have hx : |τ / 2 + (-1 / 2 + δ)| ≤ 1 := by
          rw [abs_of_nonneg (by norm_num [hτ, hδ])]; norm_num [hτ, hδ]
        have hnum := cos_lb hx
        rw [abs_of_nonneg (by norm_num [hτ, hδ])] at hnum
        have hval : Tb / 2 - τ / 2 < 1 - (τ / 2 + (-1 / 2 + δ)) ^ 2 / 2 +
            (τ / 2 + (-1 / 2 + δ)) ^ 4 / 24 - (τ / 2 + (-1 / 2 + δ)) ^ 6 / 720 -
            (τ / 2 + (-1 / 2 + δ)) ^ 8 * (9 / 322560) := by
          norm_num [hτ, hδ, hTb]
        have e : β = s / 2 + (-1 / 2 + δ) := by rw [hβ]; ring
        rw [e]
        linarith
      have hβ0 : 0 ≤ β := by rw [hβ]; linarith [hF1 m]
      have hβpi : β < Real.pi / 2 := by rw [hβ]; norm_num [hδ, hTb] at hs2 ⊢; linarith
      have hfc := far_count (m := m) hM hβ0 hβpi hcos
      have hgm := grid_mul hM hβ0
      rw [← hρ, ← hd] at hgm
      have hfc' : (2 * β * M / Real.pi - 1) * d ≤ (far.card : ℝ) * d :=
        mul_le_mul_of_nonneg_right hfc hd0.le
      rw [hsplit, hQe] at hfc'
      push_cast at hfc'
      rw [zero_add] at hfc'
      have hβ2 : β ≤ 2 := by rw [hβ]; norm_num [hδ, hTb] at hs2 ⊢; linarith
      have hβρ : β * ρ ^ 2 ≤ 2 * ρ ^ 2 := mul_le_mul_of_nonneg_right hβ2 (sq_nonneg ρ)
      have e4 : 4 * β = 2 * (s - 1) + 4 * δ := by rw [hβ]; ring
      rw [hδ] at e4
      linarith
    · -- after `(T + 1)/2` the queen's own finds are those before `τ`
      set β := (s - 1) / 2 + (τ - 1) / 4 + δ with hβ
      have hcos : Tb - s < 2 * Real.cos β := by
        have hmono := cos_half_mono hs2.le (-1 / 2 + (τ - 1) / 4 + δ)
        have hx : |(Tb + 1) / 2 / 2 + (-1 / 2 + (τ - 1) / 4 + δ)| ≤ 1 := by
          rw [abs_of_nonneg (by norm_num [hτ, hδ, hTb])]; norm_num [hτ, hδ, hTb]
        have hnum := cos_lb hx
        rw [abs_of_nonneg (by norm_num [hτ, hδ, hTb])] at hnum
        have hval : Tb / 2 - (Tb + 1) / 2 / 2 <
            1 - ((Tb + 1) / 2 / 2 + (-1 / 2 + (τ - 1) / 4 + δ)) ^ 2 / 2 +
            ((Tb + 1) / 2 / 2 + (-1 / 2 + (τ - 1) / 4 + δ)) ^ 4 / 24 -
            ((Tb + 1) / 2 / 2 + (-1 / 2 + (τ - 1) / 4 + δ)) ^ 6 / 720 -
            ((Tb + 1) / 2 / 2 + (-1 / 2 + (τ - 1) / 4 + δ)) ^ 8 * (9 / 322560) := by
          norm_num [hτ, hδ, hTb]
        have e : β = s / 2 + (-1 / 2 + (τ - 1) / 4 + δ) := by rw [hβ]; ring
        rw [e]
        linarith
      have hβ0 : 0 ≤ β := by rw [hβ]; norm_num [hτ, hδ]; linarith [hF1 m]
      have hβpi : β < Real.pi / 2 := by
        rw [hβ]; norm_num [hτ, hδ, hTb] at hT ⊢; linarith
      have hfc := far_count (m := m) hM hβ0 hβpi hcos
      have hgm := grid_mul hM hβ0
      rw [← hρ, ← hd] at hgm
      have hfc' : (2 * β * M / Real.pi - 1) * d ≤ (far.card : ℝ) * d :=
        mul_le_mul_of_nonneg_right hfc hd0.le
      rw [hsplit] at hfc'
      push_cast at hfc'
      rw [add_mul] at hfc'
      have hβ2 : β ≤ 2 := by rw [hβ]; norm_num [hτ, hδ, hTb] at hT ⊢; linarith
      have hβρ : β * ρ ^ 2 ≤ 2 * ρ ^ 2 := mul_le_mul_of_nonneg_right hβ2 (sq_nonneg ρ)
      have e4 : 4 * β = 2 * (s - 1) + (τ - 1) + 4 * δ := by rw [hβ]; ring
      rw [hδ] at e4
      clear_value d ρ β
      generalize hA1 : (farQ.card : ℝ) * d = A1 at hfc' hcQ
      generalize hA2 : (farS.card : ℝ) * d = A2 at hfc' hcS
      generalize hA0 : (2 * β * M / Real.pi - 1) * d = A0 at hfc' hgm
      generalize hB : β * ρ ^ 2 = B at hgm hβρ
      clear_value τ s
      linarith only [hgm, hfc', hcS, hcQ, e4, hβρ, hdU, hρs, hρ2]
  -- the final count: every grid point is found by time `T`
  set Q := (Finset.range M).filter (fun l => who l = q) with hQ
  set Sv := (Finset.range M).filter (fun l => ¬ who l = q) with hSv
  have hsplit : (Finset.range M).card = Q.card + Sv.card :=
    (Finset.card_filter_add_card_filter_not _).symm
  rw [Finset.card_range] at hsplit
  have hQM : ∀ l ∈ Q, l < M := fun l hl => Finset.mem_range.mp (Finset.mem_filter.mp hl).1
  have hSM : ∀ l ∈ Sv, l < M := fun l hl => Finset.mem_range.mp (Finset.mem_filter.mp hl).1
  have hcQ : (Q.card : ℝ) * d ≤ τ - 1 + d := by
    apply count_one (hRstart q) (hRspeed q) hM Q hQM (by norm_num [hτ])
    intro l hl
    have hwl := (Finset.mem_filter.mp hl).2
    refine ⟨F l, hF0 l, (hnoq l (hQM l hl) hwl).le, ?_⟩
    rw [← hwl]; exact hRwho l (hQM l hl)
  have hcS : (Sv.card : ℝ) * d ≤ 2 * (Tb - 1 + d) :=
    count_two hRstart hRspeed hM Sv hSM who q (fun l hl => (Finset.mem_filter.mp hl).2)
      (by norm_num [hTb])
      (fun l hl => ⟨F l, hF0 l, by linarith [hFT l], hRwho l (hSM l hl)⟩)
  have hMd : (M : ℝ) * d = (Q.card : ℝ) * d + (Sv.card : ℝ) * d := by
    rw [← add_mul]; congr 1; exact_mod_cast hsplit
  have hMρ : (M : ℝ) * ρ = Real.pi := by rw [hρ]; field_simp
  have hMd2 : (M : ℝ) * (2 * (ρ - ρ ^ 3 / 6)) ≤ (M : ℝ) * d :=
    mul_le_mul_of_nonneg_left hdL.le hMpos.le
  have e : (M : ℝ) * (2 * (ρ - ρ ^ 3 / 6)) = 2 * Real.pi - Real.pi * ρ ^ 2 / 3 := by
    have : (M : ℝ) * (2 * (ρ - ρ ^ 3 / 6)) = (M * ρ) * (2 - ρ ^ 2 / 3) := by ring
    rw [this, hMρ]; ring
  rw [e] at hMd2
  have hρ2' : Real.pi * ρ ^ 2 / 3 ≤ 4 * (1 / 1000000) / 3 := by
    have := mul_le_mul hpi4.le hρ2.le (sq_nonneg ρ) (by norm_num)
    linarith
  rw [hτ] at hcQ
  rw [hTb] at hcS
  clear_value d ρ
  generalize hA1 : (Q.card : ℝ) * d = A1 at hMd hcQ
  generalize hA2 : (Sv.card : ℝ) * d = A2 at hMd hcS
  generalize hA3 : (M : ℝ) * d = A3 at hMd hMd2
  have h1 : 2 * Real.pi - Real.pi * ρ ^ 2 / 3 ≤ 3563 / 2000 - 1 + d + 2 * (36306 / 10000 - 1 + d) := by
    linarith only [hcQ, hcS, hMd, hMd2]
  have h2 : d ≤ 2 / 1000000 := by linarith only [hdU, hρs]
  linarith only [h1, h2, hρ2', hpi3]

end MobilityMatters.Survey.Evacuation.LemmasDiskPriorityTwo
