module

public import MobilityMatters.Survey.Evacuation.Models.DiskTwoSpeeds
public import MobilityMatters.Survey.EvacuationDiskWirelessLower.Abstract
public import MobilityMatters.Formalization.Framework.RealPerValue
public import Mathlib.Combinatorics.Additive.CauchyDavenport

@[expose] public section

/-!
# The Half-Chord lower bound of [Lamprou2020Fast] for `V ≥ c4.97`, generated model `disk_two_speeds`

Hub task 599 (follow-up of #435, finding note 4319), family `evacuation`, variant
`disk_two_speeds`.  Source: [Lamprou2020Fast] (`papers/Lamprou2020Fast.pdf`), Lemma 14 (= Lemma 5
of [Czyzowicz2014Evacuating]), Lemma 15 (FES) and Lemma 17 (BES), §4, printed pp. 11-13.

Lemma 17 argues: for `π ≤ a ≤ min (V - 1, 2π)`, at time `(1 + a - ε)/V < 1` Slow has not reached
the boundary, so only Fast has explored, at most a length `a`; by Lemma 14 two unexplored
points are at arc distance `≥ 2π - a`, and the adversary puts the exit at the one farther from
Slow, which must still walk half the chord, `sin (a/2)`.  Hence every strategy needs
`(1 + a)/V + sin (a/2)`; with `a = 2 arccos (-2/V)`, admissible once `1 + 2 arccos (-2/V) ≤ V`,
i.e. `V ≥ c4.97 ≈ 4.96991`, this is `HC(V) = (1 + 2 arccos (-2/V))/V + √(1 - 4/V²)`, the cost of
Half-Chord (Thm 5).

The Lean proof follows this argument with two finite replacements (as in
`EvacuationDiskWirelessLower`):

* time is rescaled by `V`, so both robots have unit speed (Slow `1/V`) and the run family is a
  `WirelessLower.RunFamily 2`; first hits (`team_hit_spec`), agreement up to the first hit
  (`agree_at_limit`) and the packing bound `counting_bound` (with one robot, Fast) are reused;
* the measure of Lemma 14 is replaced by a grid of `p` equally spaced exits, `p` prime, and
  Lemma 14 by the Cauchy-Davenport theorem in `ZMod p` (`lhc_far_pair`): more than `K` unexplored
  grid points, `2K < p`, contain two at index distance in `[K, p - K]`;
* letting `p → ∞` gives the bound for every `a` (`lhc_core`).

| source | Lean name | status |
|---|---|---|
| Lemma 14 (grid form) | `lhc_far_pair`, `lhc_chord` | PROVED |
| Lemma 17, fast-explores step, one grid | `lhc_step` | PROVED |
| Lemma 17, `(1 + a)/V + sin (a/2) ≤ T`, `π ≤ a < 2π`, `1 + a < V` (abstract runs) | `lhc_core` | PROVED |
| the same over the generated model | `lhc_model_bound` | PROVED |
| `a = 2 arccos (-2/V)` admissible for `V ≥ 4.9705` | `lhc_angle` | PROVED |
| Lemma 17, second item: `HC(V)` for `V ≥ c4.97` | `halfChord_lower_large` | PROVED |

`halfChord_lower_large` is the body of the generated row
`obligation_lb_Lamprou2020Fast_disk_two_speeds_0` at `model_disk_two_speeds` with the window
`[2.745, 2.755)` of `c` replaced by `[4.969, 4.971)` (witness `c = 4.9705`); the generated row
itself (from `c2.75`) is not proved here (#435; proved in `Rows/DiskTwoSpeedsLower.lean`, hub task 7304): on `[c2.75, c4.97)` the source rests on the
Matlab-grid bound of §4.3.

Declared deviations of audit #224 used: the row is read per slice `v = V`
(`M.realParam (.speedOf 1) w = V`, item 1; the strategies quantified over solve the slice
only and may use `V`); robot `0` is Slow (speed `w.speeds 0 = 1`), robot `1` is Fast
(`Family/Domain/Disk.lean` l. 26); the score is the constant deadline `alg.T` (EF2), so the bound
is attained in every admitted instance of the slice.  The adversary's instances are the given
instance with its exit moved (`lhcWorld`), which keeps the speeds; the wireless causality is the
generated `CommOk` (no faults, `SameShape`).
-/

namespace MobilityMatters.Survey.Evacuation.DiskTwoSpeeds

open MobilityMatters.Search
open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search
open MobilityMatters.Survey.EvacuationDisk
open MobilityMatters.Survey.EvacuationDisk.WirelessLower

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "S1" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1

/-! ## Lemma 14 on a prime grid -/

open scoped Pointwise in
/-- **Lemma 14, grid form** (Cauchy-Davenport in `ZMod p`): among more than `K` of the indices
`0, …, p - 1`, `p` prime, `1 ≤ K`, `2K < p`, two differ by an amount in `[K, p - K]`. -/
theorem lhc_far_pair {p K : ℕ} (hp : p.Prime) (hK1 : 1 ≤ K) (hK : 2 * K < p)
    (U : Finset ℕ) (hU : ∀ l ∈ U, l < p) (hcard : K + 1 ≤ U.card) :
    ∃ l₁ ∈ U, ∃ l₂ ∈ U, l₂ < l₁ ∧ K ≤ l₁ - l₂ ∧ l₁ - l₂ ≤ p - K := by
  by_contra hno
  push Not at hno
  let S : Finset (ZMod p) := U.image (fun l : ℕ => ((l : ℕ) : ZMod p))
  have hinj : Set.InjOn (fun l : ℕ => ((l : ℕ) : ZMod p)) U := by
    intro a ha b hb hab
    have h := congrArg ZMod.val hab
    simp only [ZMod.val_natCast] at h
    rwa [Nat.mod_eq_of_lt (hU a ha), Nat.mod_eq_of_lt (hU b hb)] at h
  have hS : S.card = U.card := Finset.card_image_of_injOn hinj
  have hUne : U.Nonempty := Finset.card_pos.mp (by omega)
  have hSne : S.Nonempty := hUne.image _
  have hcd := ZMod.cauchy_davenport hp hSne hSne.neg
  rw [Finset.card_neg, hS] at hcd
  let W : Finset (ZMod p) := (Finset.range K).image (fun j : ℕ => ((j : ℕ) : ZMod p)) ∪
    (Finset.range K).image (fun j : ℕ => -((j : ℕ) : ZMod p))
  have hW : W.card ≤ 2 * K := by
    calc W.card ≤ ((Finset.range K).image (fun j : ℕ => ((j : ℕ) : ZMod p))).card +
          ((Finset.range K).image (fun j : ℕ => -((j : ℕ) : ZMod p))).card := Finset.card_union_le _ _
      _ ≤ (Finset.range K).card + (Finset.range K).card :=
          add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * K := by rw [Finset.card_range]; ring
  have hfirst : ∀ j, j < K → ((j : ℕ) : ZMod p) ∈ W := fun j hj =>
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩)
  have hsecond : ∀ j, j < K → -((j : ℕ) : ZMod p) ∈ W := fun j hj =>
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩)
  have hsub : S + -S ⊆ W := by
    intro x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Finset.mem_add.mp hx
    obtain ⟨l₁, hl₁, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨y', hy', rfl⟩ := Finset.mem_neg.mp hz
    obtain ⟨l₂, hl₂, rfl⟩ := Finset.mem_image.mp hy'
    have hp₁ := hU l₁ hl₁
    have hp₂ := hU l₂ hl₂
    rcases lt_trichotomy l₂ l₁ with hlt | heq | hlt
    · have hcast : ((l₁ : ℕ) : ZMod p) + -((l₂ : ℕ) : ZMod p) = ((l₁ - l₂ : ℕ) : ZMod p) := by
        rw [Nat.cast_sub hlt.le]; ring
      rw [hcast]
      by_cases hd : l₁ - l₂ < K
      · exact hfirst _ hd
      · have hbig := hno l₁ hl₁ l₂ hl₂ hlt (by omega)
        have hc2 : ((l₁ - l₂ : ℕ) : ZMod p) = -((p - (l₁ - l₂) : ℕ) : ZMod p) := by
          rw [Nat.cast_sub (by omega : l₁ - l₂ ≤ p), ZMod.natCast_self]; ring
        rw [hc2]
        exact hsecond _ (by omega)
    · subst heq
      rw [add_neg_cancel]
      simpa using hfirst 0 (by omega)
    · have hcast : ((l₁ : ℕ) : ZMod p) + -((l₂ : ℕ) : ZMod p) = -((l₂ - l₁ : ℕ) : ZMod p) := by
        rw [Nat.cast_sub hlt.le]; ring
      rw [hcast]
      by_cases hd : l₂ - l₁ < K
      · exact hsecond _ hd
      · have hbig := hno l₂ hl₂ l₁ hl₁ hlt (by omega)
        have hc2 : -((l₂ - l₁ : ℕ) : ZMod p) = ((p - (l₂ - l₁) : ℕ) : ZMod p) := by
          rw [Nat.cast_sub (by omega : l₂ - l₁ ≤ p), ZMod.natCast_self]; ring
        rw [hc2]
        exact hfirst _ (by omega)
  have hfin := hcd.trans ((Finset.card_le_card hsub).trans hW)
  rcases min_le_iff.mp hfin with h | h <;> omega

/-- Two grid points whose indices differ by an amount in `[K, p - K]`, `2K < p`, are at least
`2 sin (πK/p)` apart. -/
theorem lhc_chord {p K l₁ l₂ : ℕ} (hK : 2 * K < p) (h21 : l₂ < l₁)
    (hlo : K ≤ l₁ - l₂) (hhi : l₁ - l₂ ≤ p - K) :
    2 * Real.sin (Real.pi * K / p) ≤ dist (gridPt p l₁) (gridPt p l₂) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hsq := dist_circlePoint_sq (2 * Real.pi * l₁ / p) (2 * Real.pi * l₂ / p)
  set θ : ℝ := Real.pi * ((l₁ : ℝ) - l₂) / p with hθ
  have harg : 2 * Real.pi * l₁ / p - 2 * Real.pi * l₂ / p = 2 * θ := by
    rw [hθ]; field_simp
  rw [harg, two_sub_two_cos_two_mul] at hsq
  have hdK : (K : ℝ) ≤ (l₁ : ℝ) - l₂ := by
    have h1 : K + l₂ ≤ l₁ := by omega
    have h2 : ((K : ℝ) + l₂) ≤ l₁ := by exact_mod_cast h1
    linarith
  have hdK' : (l₁ : ℝ) - l₂ ≤ p - K := by
    have h1 : l₁ + K ≤ p + l₂ := by omega
    have h2 : ((l₁ : ℝ) + K) ≤ p + l₂ := by exact_mod_cast h1
    linarith
  have h2K : 2 * (K : ℝ) < p := by exact_mod_cast hK
  set a : ℝ := Real.pi * K / p with ha
  have ha0 : 0 ≤ a := by positivity
  have ha2 : a ≤ Real.pi / 2 := by
    rw [ha, div_le_div_iff₀ hp (by norm_num)]
    nlinarith [Real.pi_pos]
  have hθ1 : a ≤ θ := by
    rw [ha, hθ]
    apply div_le_div_of_nonneg_right _ hp.le
    exact mul_le_mul_of_nonneg_left hdK Real.pi_pos.le
  have hθ2 : θ ≤ Real.pi - a := by
    have h1 : Real.pi - a = Real.pi * (p - K) / p := by rw [ha]; field_simp
    rw [h1, hθ]
    apply div_le_div_of_nonneg_right _ hp.le
    exact mul_le_mul_of_nonneg_left hdK' Real.pi_pos.le
  have hs := sin_ge_of_mem ha0 ha2 hθ1 hθ2
  have hs0 : 0 ≤ Real.sin a := Real.sin_nonneg_of_nonneg_of_le_pi ha0 (by linarith [Real.pi_pos])
  have hd0 : 0 ≤ dist (gridPt p l₁) (gridPt p l₂) := dist_nonneg
  have hsq' : (2 * Real.sin a) ^ 2 ≤ dist (gridPt p l₁) (gridPt p l₂) ^ 2 := by
    unfold gridPt; rw [hsq]; nlinarith
  nlinarith

/-! ## The fast-explores argument on one grid -/

/-- **Lemma 17 on one grid**, in time rescaled by `V`: both robots of unit speed, Slow
(robot `0`) of speed `1/V`, `1 + a < V`.  If `K` and the prime `p` leave room for more than `K`
unexplored grid points at time `1 + a`, the deadline is at least `1 + a + V sin (πK/p)`. -/
theorem lhc_step {run : E → Fin 2 → ℝ → E} {T V a : ℝ} (h : RunFamily 2 run T)
    (hV : 0 < V) (hslow : ∀ q ∈ S1, SpeedBounded (1 / V) (run q 0))
    (ha0 : 0 ≤ a) (haV : 1 + a < V)
    {p K : ℕ} (hp : p.Prime) (hK1 : 1 ≤ K) (hK : 2 * K < p)
    (hroom : (K : ℝ) + 2 + a / (2 * Real.sin (Real.pi / p)) ≤ p) :
    1 + a + V * Real.sin (Real.pi * K / p) ≤ T := by
  classical
  have hp2 : 2 ≤ p := hp.two_le
  let pt : ℕ → E := gridPt p
  have hpt : ∀ l, pt l ∈ S1 := fun l => gridPt_mem p l
  -- Slow is strictly inside the disk before time `V`
  have hinside : ∀ q ∈ S1, ∀ s, 0 ≤ s → s < V → run q 0 s ≠ q := by
    intro q hq s hs hsV heq
    have h1 := hslow q hq 0 s le_rfl hs
    rw [h.start q hq 0, heq, dist_comm] at h1
    rw [Metric.mem_sphere] at hq
    have h2 : 1 / V * (s - 0) < 1 := by
      rw [sub_zero, one_div, inv_mul_lt_iff₀ hV, mul_one]; exact hsV
    linarith
  -- first hits
  have hex : ∀ l, ∃ F : ℝ, 0 ≤ F ∧ (∃ i, run (pt l) i F = pt l) ∧
      ∀ i t, 0 ≤ t → run (pt l) i t = pt l → F ≤ t := fun l =>
    team_hit_spec (by norm_num) (h.speed _ (hpt l)) (fun i => by
      obtain ⟨t, ht0, -, ht⟩ := h.solve _ (hpt l) i
      exact ⟨t, ht0, ht⟩)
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
  -- the grid spacing
  have hpR : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  set d : ℝ := 2 * Real.sin (Real.pi / (p : ℝ)) with hd
  have hdpos : 0 < d := by
    have h1 : Real.pi / (p : ℝ) < Real.pi := by
      rw [div_lt_iff₀ hpR]
      have : (2 : ℝ) ≤ p := by exact_mod_cast hp2
      nlinarith [Real.pi_pos]
    have := Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hpR) h1
    rw [hd]; linarith
  -- the run of the exit found last
  obtain ⟨q, hqM, hqmax⟩ := Finset.exists_max_image (Finset.range p) F
    ⟨0, Finset.mem_range.mpr (by omega)⟩
  let G := (Finset.range p).filter (fun l => F l ≤ 1 + a)
  let U := (Finset.range p).filter (fun l => ¬ F l ≤ 1 + a)
  have hGU : G.card + U.card = p := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_range]
  -- counting: only Fast has explored by time `1 + a`
  have hcount : (G.card : ℝ) * d ≤ a + d := by
    by_cases hGe : G = ∅
    · rw [hGe, Finset.card_empty, Nat.cast_zero, zero_mul]
      linarith
    have hGne : G.Nonempty := Finset.nonempty_iff_ne_empty.mpr hGe
    let toExit : ℕ → Exit := fun l => ⟨pt l, hpt l⟩
    let P : Finset Exit := G.image toExit
    have hinj : Set.InjOn toExit G := by
      intro x hx y hy hxy
      by_contra hne
      have hx' := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
      have hy' := Finset.mem_range.mp (Finset.mem_filter.mp hy).1
      have hs := gridPt_sep hp2 hx' hy' hne
      have : pt x = pt y := congrArg Exit.pos hxy
      change gridPt p x = gridPt p y at this
      rw [this, dist_self] at hs
      linarith
    have hPcard : P.card = G.card := Finset.card_image_of_injOn hinj
    have hb := counting_bound (k := 1) le_rfl (fun _ => run (pt q) 1)
      (fun _ => h.start _ (hpt q) 1) (fun _ => h.speed _ (hpt q) 1) P (hGne.image _) d hdpos
      (by
        intro e₁ he₁ e₂ he₂ hne
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp he₁
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp he₂
        have hxy : x ≠ y := fun h' => hne (by rw [h'])
        exact gridPt_sep hp2 (Finset.mem_range.mp (Finset.mem_filter.mp hx).1)
          (Finset.mem_range.mp (Finset.mem_filter.mp hy).1) hxy)
      (1 + a) (by linarith)
      (by
        intro e he
        obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp he
        have hlM := (Finset.mem_filter.mp hl).1
        have hlx := (Finset.mem_filter.mp hl).2
        obtain ⟨i, hi⟩ := hFhit l
        have hi01 : i = 0 ∨ i = 1 := by fin_cases i <;> simp
        rcases hi01 with rfl | rfl
        · exact absurd hi (hinside (pt l) (hpt l) (F l) (hF0 l) (by linarith))
        · have hag := agree_first l q (hqmax l hlM) 1
          rw [hi] at hag
          exact ⟨0, F l, hF0 l, hlx, hag.symm⟩)
    rw [hPcard] at hb
    have he : ((1 : ℕ) : ℝ) * ((1 + a) - 1 + d) = a + d := by push_cast; ring
    rw [he] at hb
    exact hb
  have hGle : (G.card : ℝ) ≤ a / d + 1 := by
    rw [div_add_one hdpos.ne', le_div_iff₀ hdpos]
    linarith
  have hUcard : K + 1 ≤ U.card := by
    have h1 : ((G.card + U.card : ℕ) : ℝ) = p := by exact_mod_cast hGU
    push_cast at h1
    have : (K : ℝ) + 1 ≤ U.card := by linarith
    exact_mod_cast this
  obtain ⟨l₁, hl₁, l₂, hl₂, h21, hlo, hhi⟩ := lhc_far_pair hp hK1 hK U
    (fun l hl => Finset.mem_range.mp (Finset.mem_filter.mp hl).1) hUcard
  have h₁x : 1 + a < F l₁ := lt_of_not_ge (Finset.mem_filter.mp hl₁).2
  have h₂x : 1 + a < F l₂ := lt_of_not_ge (Finset.mem_filter.mp hl₂).2
  have hch := lhc_chord (p := p) hK h21 hlo hhi
  -- the two runs agree at time `1 + a`
  have hag : run (pt l₁) 0 (1 + a) = run (pt l₂) 0 (1 + a) :=
    h.agree _ _ (hpt l₁) (hpt l₂) (1 + a) (by linarith)
      (fun j u hu0 hus hu => by have := hFmin l₁ j u hu0 hu; linarith)
      (fun j u hu0 hus hu => by have := hFmin l₂ j u hu0 hu; linarith) 0
  -- Slow still has to reach the exit
  have hreach : ∀ l, dist (run (pt l) 0 (1 + a)) (pt l) ≤ 1 / V * (T - (1 + a)) := by
    intro l
    obtain ⟨t, ht0, htT, ht⟩ := h.solve _ (hpt l) 0
    have htV : V ≤ t := by
      by_contra hlt
      exact hinside _ (hpt l) t ht0 (lt_of_not_ge hlt) ht
    have hsp := hslow _ (hpt l) (1 + a) t (by linarith) (by linarith)
    rw [ht] at hsp
    exact hsp.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have htri := dist_triangle (pt l₁) (run (pt l₁) 0 (1 + a)) (pt l₂)
  have h1 := hreach l₁
  have h2 := hreach l₂
  rw [← hag] at h2
  rw [dist_comm] at h1
  have hsin : Real.sin (Real.pi * K / p) ≤ 1 / V * (T - (1 + a)) := by
    change 2 * Real.sin (Real.pi * K / p) ≤ dist (pt l₁) (pt l₂) at hch
    linarith
  have hm := mul_le_mul_of_nonneg_left hsin hV.le
  rw [← mul_assoc, mul_one_div_cancel hV.ne', one_mul] at hm
  linarith

/-! ## The limit over the grids -/

/-- **The choice of the grid**: for `π ≤ a < 2π` and `0 < δ ≤ min 1 ((π - a/2)/2)` there are a
prime `p` and `K` with the room of `lhc_step` and `π - a/2 - δ ≤ πK/p ≤ π/2`. -/
theorem lhc_grid {a δ : ℝ} (ha : Real.pi ≤ a) (ha2 : a < 2 * Real.pi) (hδ0 : 0 < δ)
    (hδφ : δ ≤ (Real.pi - a / 2) / 2) :
    ∃ p K : ℕ, p.Prime ∧ 1 ≤ K ∧ 2 * K < p ∧
      (K : ℝ) + 2 + a / (2 * Real.sin (Real.pi / p)) ≤ p ∧
      Real.pi - a / 2 - δ ≤ Real.pi * K / p ∧ Real.pi * K / p ≤ Real.pi / 2 := by
  have hpi3 := Real.pi_gt_three
  have hpi4 := Real.pi_lt_d2
  obtain ⟨p, hpge, hp⟩ := Nat.exists_infinite_primes (⌈4 * Real.pi / δ⌉₊ + 7)
  have h4δ : 0 < 4 * Real.pi / δ := by positivity
  have hpR : 4 * Real.pi / δ + 7 ≤ (p : ℝ) := by
    have h1 : 4 * Real.pi / δ ≤ (⌈4 * Real.pi / δ⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈4 * Real.pi / δ⌉₊ + 7 : ℕ) : ℝ) ≤ p := by exact_mod_cast hpge
    push_cast at h2
    linarith
  have hp0 : (0 : ℝ) < p := by linarith
  have hpδ : 4 * Real.pi ≤ p * δ := by
    have h1 : 4 * Real.pi / δ ≤ p := by linarith
    have := (div_le_iff₀ hδ0).mp h1
    linarith
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = p * (Real.pi - a / 2 - δ) / Real.pi := ⟨_, rfl⟩
  have hyπ : y * Real.pi = p * (Real.pi - a / 2 - δ) := by rw [hy]; field_simp
  have hypos : 0 < y := by
    rw [hy]; apply div_pos _ Real.pi_pos; apply mul_pos hp0; linarith
  have hKy : y ≤ (⌈y⌉₊ : ℝ) := Nat.le_ceil y
  have hKy1 : (⌈y⌉₊ : ℝ) < y + 1 := Nat.ceil_lt_add_one hypos.le
  have hK1 : 1 ≤ ⌈y⌉₊ := by
    have h1 : (0 : ℝ) < ⌈y⌉₊ := lt_of_lt_of_le hypos hKy
    have h2 : 0 < ⌈y⌉₊ := by exact_mod_cast h1
    omega
  have h2K : 2 * ⌈y⌉₊ < p := by
    have h1 : p * (Real.pi - a / 2) ≤ p * (Real.pi / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hp0.le
    have h2 : 2 * y * Real.pi ≤ (p - 8) * Real.pi := by linarith
    have h3 : 2 * y ≤ p - 8 := le_of_mul_le_mul_right h2 Real.pi_pos
    have h4 : 2 * (⌈y⌉₊ : ℝ) < p := by linarith
    exact_mod_cast h4
  refine ⟨p, ⌈y⌉₊, hp, hK1, h2K, ?_, ?_, ?_⟩
  · obtain ⟨x, hx⟩ : ∃ x : ℝ, x = Real.pi / p := ⟨_, rfl⟩
    rw [← hx]
    have hx0 : 0 < x := by rw [hx]; exact div_pos Real.pi_pos hp0
    have hpx : (p : ℝ) * x = Real.pi := by rw [hx]; field_simp
    have hx2 : x ≤ 1 / 2 := by
      rw [hx, div_le_iff₀ hp0]; linarith
    have hd0 : 2 * (x - x ^ 3 / 6) < 2 * Real.sin x := by linarith [Real.sin_gt_sub_cube hx0]
    have hxx : x ^ 2 ≤ x / 2 := by nlinarith
    have hx3 : x ^ 3 ≤ x / 4 := by
      have h1 : x ^ 2 ≤ 1 / 4 := by nlinarith
      have h2 := mul_le_mul_of_nonneg_left h1 hx0.le
      have h3 : x ^ 3 = x * x ^ 2 := by ring
      linarith
    have hd0' : 0 < 2 * (x - x ^ 3 / 6) := by linarith
    have h1 : a / (2 * Real.sin x) ≤ a / (2 * (x - x ^ 3 / 6)) :=
      div_le_div_of_nonneg_left (by linarith) hd0' hd0.le
    have h2 : a / (2 * (x - x ^ 3 / 6)) ≤ p * a / (2 * Real.pi) + 1 := by
      rw [div_le_iff₀ hd0']
      have hpne : (p : ℝ) ≠ 0 := hp0.ne'
      have hxne : x ≠ 0 := hx0.ne'
      have e1 : p * a / (2 * Real.pi) * (2 * (x - x ^ 3 / 6)) = a * (1 - x ^ 2 / 6) := by
        rw [← hpx]; field_simp
      have ha7 : a ≤ 7 := by linarith
      have h3 : a * x ^ 2 ≤ 7 * (x / 2) := by
        have := mul_le_mul ha7 hxx (sq_nonneg x) (by norm_num)
        linarith
      have e2 : (p * a / (2 * Real.pi) + 1) * (2 * (x - x ^ 3 / 6)) =
          a * (1 - x ^ 2 / 6) + 2 * (x - x ^ 3 / 6) := by rw [add_mul, e1, one_mul]
      rw [e2]
      linarith
    have hyexp : y = p - p * a / (2 * Real.pi) - p * δ / Real.pi := by
      rw [hy]; field_simp
    have hpδπ : 4 ≤ p * δ / Real.pi := by
      rw [le_div_iff₀ Real.pi_pos]; linarith
    linarith
  · rw [le_div_iff₀ hp0]
    have := mul_le_mul_of_nonneg_right hKy Real.pi_pos.le
    linarith
  · rw [div_le_div_iff₀ hp0 (by norm_num)]
    have h1 : (2 * ⌈y⌉₊ : ℝ) ≤ p := by exact_mod_cast h2K.le
    nlinarith [Real.pi_pos]

/-- **Lemma 17 for a family of runs** (time rescaled by `V`): for `π ≤ a < 2π` and
`1 + a < V`, the deadline is at least `1 + a + V sin (a/2)`. -/
theorem lhc_core {run : E → Fin 2 → ℝ → E} {T V a : ℝ} (h : RunFamily 2 run T)
    (hV : 0 < V) (hslow : ∀ q ∈ S1, SpeedBounded (1 / V) (run q 0))
    (ha : Real.pi ≤ a) (ha2 : a < 2 * Real.pi) (haV : 1 + a < V) :
    1 + a + V * Real.sin (a / 2) ≤ T := by
  by_contra hT
  push Not at hT
  have hpi3 := Real.pi_gt_three
  have hφ0 : 0 < Real.pi - a / 2 := by linarith
  have hsinφ : V * Real.sin (a / 2) = V * Real.sin (Real.pi - a / 2) := by rw [Real.sin_pi_sub]
  obtain ⟨gap, hgap⟩ : ∃ g : ℝ, g = 1 + a + V * Real.sin (a / 2) - T := ⟨_, rfl⟩
  have hgap0 : 0 < gap := by rw [hgap]; linarith
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = min (min (gap / (2 * V)) ((Real.pi - a / 2) / 2)) 1 := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by
    rw [hδ]; exact lt_min (lt_min (by positivity) (by linarith)) one_pos
  have hδφ : δ ≤ (Real.pi - a / 2) / 2 := by
    rw [hδ]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hδg : δ ≤ gap / (2 * V) := by
    rw [hδ]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hVδ : V * δ < gap := by
    have h1 : V * δ ≤ V * (gap / (2 * V)) := mul_le_mul_of_nonneg_left hδg hV.le
    have h2 : V * (gap / (2 * V)) = gap / 2 := by field_simp
    linarith
  obtain ⟨p, K, hp, hK1, h2K, hroom, hang1, hang2⟩ := lhc_grid ha ha2 hδ0 hδφ
  have hstep := lhc_step h hV hslow (by linarith) haV hp hK1 h2K hroom
  have hs1 : Real.sin (Real.pi - a / 2 - δ) ≤ Real.sin (Real.pi * K / p) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hang2 hang1
  have hs2 : Real.sin (Real.pi - a / 2) - δ ≤ Real.sin (Real.pi - a / 2 - δ) := by
    have h1 := Real.abs_sin_sub_sin_le (Real.pi - a / 2) (Real.pi - a / 2 - δ)
    rw [show Real.pi - a / 2 - (Real.pi - a / 2 - δ) = δ by ring, abs_of_pos hδ0] at h1
    linarith [le_abs_self (Real.sin (Real.pi - a / 2) - Real.sin (Real.pi - a / 2 - δ))]
  have h3 : V * (Real.sin (Real.pi - a / 2) - δ) ≤ V * Real.sin (Real.pi * K / p) :=
    mul_le_mul_of_nonneg_left (hs2.trans hs1) hV.le
  linarith only [hstep, h3, hsinφ, hgap, hVδ]

/-! ## The generated model -/

/-- A speed bound survives a larger constant. -/
theorem lhc_speed_mono {γ : ℝ → E} {c c' : ℝ} (h : SpeedBounded c γ) (hc : c ≤ c') :
    SpeedBounded c' γ := by
  intro s t hs hst
  exact (h s t hs hst).trans (mul_le_mul_of_nonneg_right hc (by linarith))

/-- Rescaling time by `V > 0` divides the speed by `V`. -/
theorem lhc_rescale {γ : ℝ → E} {c V : ℝ} (hV : 0 < V) (h : SpeedBounded c γ) :
    SpeedBounded (c / V) (fun s => γ (s / V)) := by
  intro s t hs hst
  have h1 := h (s / V) (t / V) (div_nonneg hs hV.le) (div_le_div_of_nonneg_right hst hV.le)
  calc dist (γ (s / V)) (γ (t / V)) ≤ c * (t / V - s / V) := h1
    _ = c / V * (t - s) := by ring

/-- The instance `w` with its single exit moved to `p` (same speeds, same team). -/
noncomputable def lhcWorld (w : SearchInstance) (p : E) : SearchInstance :=
  { w with hidden := p, exits := {p} }

/-- Moving the exit of a well-formed instance `w` of `parts_disk_two_speeds` to a point `p` of the
unit circle gives a well-formed instance again: the team, speeds, start and fault bound are
unchanged, the hidden point is the boundary point `p`, and `p` is the single exit. Used in
`lhc_model_bound` for every adversary instance `lhcWorld w₀ p`. -/
theorem lhcWorld_wf {w : SearchInstance} (hw : Compose.WellFormed Models.parts_disk_two_speeds w)
    {p : E} (hp : p ∈ S1) : Compose.WellFormed Models.parts_disk_two_speeds (lhcWorld w p) := by
  obtain ⟨h1, -, h3, h4, h5, h6, h7, h8⟩ := hw
  refine ⟨h1, ?_, ⟨hp, h3.2.1, h3.2.2.1, by simp [lhcWorld]⟩, h4, h5, h6, h7, h8⟩
  change MobilityMatters.Problems.OneExit ({p} : Finset E)
  simp [MobilityMatters.Problems.OneExit]

/-- Any two instances `lhcWorld w p` and `lhcWorld w q` have the same shape: they differ only in
the hidden point and the exit, which `SameShape` does not compare. This is the hypothesis of
the generated `CommOk` communication condition, used in `lhc_model_bound`. -/
theorem lhcWorld_sameShape (w : SearchInstance) (p q : E) :
    SameShape (lhcWorld w p) (lhcWorld w q) := by
  simp [SameShape, lhcWorld]

/-- **Lemma 17 in the generated model**: every strategy that solves the slice `v = V` has
deadline at least `(1 + a)/V + sin (a/2)`, for `π ≤ a < 2π` and `1 + a < V`. -/
theorem lhc_model_bound {V a : ℝ} (hV : 1 < V) (ha : Real.pi ≤ a) (ha2 : a < 2 * Real.pi)
    (haV : 1 + a < V) (A : Models.model_disk_two_speeds.Algo)
    (hsol : ∀ w : Models.model_disk_two_speeds.World, Models.model_disk_two_speeds.admits A w →
      Models.model_disk_two_speeds.realParam (.speedOf 1) w = V →
      Models.model_disk_two_speeds.Solves A w)
    (w₀ : Models.model_disk_two_speeds.World) (hadm : Models.model_disk_two_speeds.admits A w₀)
    (hD : w₀.val.speeds 1 = V) :
    (1 + a) / V + Real.sin (a / 2) ≤ A.val.T := by
  have hV0 : 0 < V := by linarith
  have hadm' : Compose.Admissible Models.parts_disk_two_speeds A.val := A.property
  obtain ⟨hk, hstart, hspeed, -, hcomm, -, -, -⟩ := hadm'
  have hk2 : A.val.k = 2 := hk
  have hw₀ : Compose.WellFormed Models.parts_disk_two_speeds w₀.val := w₀.property
  have hsp0 : w₀.val.speeds 0 = 1 := hw₀.2.2.2.2.2.2.1.2.1
  have hfaulty : w₀.val.faulty = ∅ :=
    Finset.card_eq_zero.mp (Nat.le_zero.mp hw₀.2.2.2.2.2.1)
  let wp : E → SearchInstance := fun p => lhcWorld w₀.val p
  let ix : Fin 2 → Fin A.val.k := fun i => Fin.cast hk2.symm i
  let run : E → Fin 2 → ℝ → E := fun p i s => A.val.γ (wp p) A.val.coins (ix i) (s / V)
  have hspd : ∀ p ∈ S1, ∀ i : Fin 2,
      SpeedBounded (w₀.val.speeds i.val / V) (run p i) := by
    intro p hp i
    have hb : SpeedBounded (w₀.val.speeds (ix i).val) (A.val.γ (wp p) A.val.coins (ix i)) :=
      (hspeed (wp p) (lhcWorld_wf hw₀ hp)).2 (ix i)
    exact lhc_rescale hV0 hb
  have hslow : ∀ q ∈ S1, SpeedBounded (1 / V) (run q 0) := by
    intro q hq
    have := hspd q hq 0
    simp only [Fin.val_zero, hsp0] at this
    exact this
  have hfam : RunFamily 2 run (V * A.val.T) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p hp i
      show A.val.γ (wp p) A.val.coins (ix i) (0 / V) = 0
      rw [zero_div, hstart (wp p) (lhcWorld_wf hw₀ hp) A.val.coins (ix i)]
      exact hw₀.2.2.1.2.2.1
    · intro p hp i
      apply lhc_speed_mono (hspd p hp i)
      have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      rcases hi with rfl | rfl
      · simp only [Fin.val_zero, hsp0]
        rw [div_le_one hV0]; exact hV.le
      · simp only [Fin.val_one, hD]
        rw [div_self hV0.ne']
    · intro p q hp hq s hs0 hnp hnq i
      by_contra hne
      obtain ⟨j, u, hu0, hus, hnews⟩ := hcomm (wp p) (wp q) (lhcWorld_wf hw₀ hp)
        (lhcWorld_wf hw₀ hq) (lhcWorld_sameShape w₀.val p q) A.val.coins (ix i) (s / V) hne
      have hjx : ix (Fin.cast hk2 j) = j := Fin.ext rfl
      rcases hnews with ⟨-, s', hs'0, hs'u, hs'⟩ | ⟨-, s', hs'0, hs'u, hs'⟩
      · apply hnp (Fin.cast hk2 j) (V * s') (by positivity)
        · have := (le_div_iff₀ hV0).mp (hs'u.trans hus); linarith
        · show A.val.γ (wp p) A.val.coins (ix (Fin.cast hk2 j)) (V * s' / V) = p
          rw [mul_div_cancel_left₀ _ hV0.ne', hjx]
          exact hs'
      · apply hnq (Fin.cast hk2 j) (V * s') (by positivity)
        · have := (le_div_iff₀ hV0).mp (hs'u.trans hus); linarith
        · show A.val.γ (wp q) A.val.coins (ix (Fin.cast hk2 j)) (V * s' / V) = q
          rw [mul_div_cancel_left₀ _ hV0.ne', hjx]
          exact hs'
    · intro p hp i
      have hsolp : ∀ i : Fin A.val.k, i.val ∉ (wp p).faulty → ∃ t, 0 ≤ t ∧ t ≤ A.val.T ∧
          ∃ e ∈ (wp p).exits, A.val.γ (wp p) A.val.coins i t = e :=
        hsol ⟨wp p, lhcWorld_wf hw₀ hp⟩ hadm hD
      obtain ⟨t, ht0, htT, e, he, het⟩ := hsolp (ix i) (by
        show (ix i).val ∉ w₀.val.faulty
        rw [hfaulty]; simp)
      have hep : e = p := Finset.mem_singleton.mp he
      refine ⟨V * t, by positivity, mul_le_mul_of_nonneg_left htT hV0.le, ?_⟩
      show A.val.γ (wp p) A.val.coins (ix i) (V * t / V) = p
      rw [mul_div_cancel_left₀ _ hV0.ne', het, hep]
  have hcore := lhc_core hfam hV0 hslow ha ha2 haV
  rw [div_add' _ _ _ hV0.ne', div_le_iff₀ hV0]
  linarith

/-- For `V ≥ 4.9705` the angle `a = 2 arccos (-2/V)` satisfies `π ≤ a < 2π` and `1 + a < V`
(the threshold `c4.97 ≈ 4.96991` of Lemma 17). -/
theorem lhc_angle {V : ℝ} (hV : 4.9705 ≤ V) :
    Real.pi ≤ 2 * Real.arccos (-2 / V) ∧ 2 * Real.arccos (-2 / V) < 2 * Real.pi ∧
      1 + 2 * Real.arccos (-2 / V) < V := by
  have hV0 : 0 < V := by linarith
  have h2V : 0 < 2 / V := by positivity
  have h2V1 : 2 / V < 1 := (div_lt_one hV0).mpr (by linarith)
  have hneg : -2 / V = -(2 / V) := by ring
  have hy1 : -1 < -2 / V := by rw [hneg]; linarith
  have hpi3 := Real.pi_gt_three
  refine ⟨?_, ?_, ?_⟩
  · have h1 : Real.arcsin (-2 / V) ≤ 0 := Real.arcsin_nonpos.mpr (by rw [hneg]; linarith)
    rw [Real.arccos_eq_pi_div_two_sub_arcsin]
    linarith
  · have := Real.arccos_lt_pi.mpr hy1
    linarith
  · by_cases hbig : 2 * Real.pi + 1 ≤ V
    · have := Real.arccos_lt_pi.mpr hy1
      linarith
    · push Not at hbig
      set θ : ℝ := (V - 1) / 2 with hθ
      have hθ0 : 0 ≤ θ := by rw [hθ]; linarith
      have hθπ : θ ≤ Real.pi := by rw [hθ]; linarith
      have hc0 : (4.9705 - 1) / 2 ≤ θ := by rw [hθ]; linarith
      have hcos : Real.cos θ ≤ Real.cos ((4.9705 - 1) / 2) :=
        Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num) hθπ hc0
      have hy : (0.41445 : ℝ) ≤ (4.9705 - 1) / 2 - Real.pi / 2 := by
        linarith [Real.pi_lt_d6]
      have hy2 : (4.9705 - 1) / 2 - Real.pi / 2 ≤ Real.pi / 2 := by linarith
      have hsin1 : Real.sin 0.41445 ≤ Real.sin ((4.9705 - 1) / 2 - Real.pi / 2) :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hy2 hy
      have hsin2 := Real.sin_gt_sub_cube (x := 0.41445) (by norm_num)
      have hcs : Real.sin ((4.9705 - 1) / 2 - Real.pi / 2) = -Real.cos ((4.9705 - 1) / 2) :=
        Real.sin_sub_pi_div_two _
      have hnum : (2 : ℝ) / 4.9705 < 0.41445 - 0.41445 ^ 3 / 6 := by norm_num
      have hVc : 2 / V ≤ 2 / 4.9705 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hV
      have hlt : Real.cos θ < -2 / V := by rw [hneg]; linarith
      have hmem1 : Real.cos θ ∈ Set.Icc (-1 : ℝ) 1 := ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
      have hmem2 : -2 / V ∈ Set.Icc (-1 : ℝ) 1 := ⟨hy1.le, by rw [hneg]; linarith⟩
      have h1 := Real.strictAntiOn_arccos hmem1 hmem2 hlt
      rw [Real.arccos_cos hθ0 hθπ] at h1
      rw [hθ] at h1
      linarith

/-- **[Lamprou2020Fast] Lemma 17, second item, in the generated model**: for every `V ≥ c`,
`c = 4.9705 ∈ [4.969, 4.971)`, every strategy that solves the slice `v = V` needs
`HC(V) = (1 + 2 arccos (-2/V))/V + √(1 - 4/V²)` (the body of
`obligation_lb_Lamprou2020Fast_disk_two_speeds_0` with the window `[4.969, 4.971)`). -/
theorem halfChord_lower_large :
    ∃ c : ℝ, 4.969 ≤ c ∧ c < 4.971 ∧ ∀ V : ℝ, c ≤ V →
      RNeedsOn Models.model_disk_two_speeds
        (fun w => Models.model_disk_two_speeds.realParam (.speedOf 1) w = V)
        (fun _ => (1 + 2 * Real.arccos (-2 / V)) / V + Real.sqrt (1 - 4 / V ^ 2)) := by
  refine ⟨4.9705, by norm_num, by norm_num, ?_⟩
  intro V hV A hsol w₀ hadm₀ hD₀ ε hε
  refine ⟨w₀, hadm₀, hD₀, ?_⟩
  obtain ⟨h1, h2, h3⟩ := lhc_angle hV
  have hb := lhc_model_bound (by linarith) h1 h2 h3 A hsol w₀ hadm₀ hD₀
  have hsin : Real.sin (2 * Real.arccos (-2 / V) / 2) = Real.sqrt (1 - 4 / V ^ 2) := by
    rw [mul_div_cancel_left₀ _ two_ne_zero, Real.sin_arccos]
    congr 1
    ring
  rw [hsin] at hb
  change (1 + 2 * Real.arccos (-2 / V)) / V + Real.sqrt (1 - 4 / V ^ 2) - ε ≤
    A.val.dist.expect (fun _ => A.val.T)
  rw [SearchDistribution.expect_const]
  linarith

end MobilityMatters.Survey.Evacuation.DiskTwoSpeeds
