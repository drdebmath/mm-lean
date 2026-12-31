module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseHalfShortTransferDest

@[expose] public section

/-!
# Disk and destinations during the singleton relay

| Source | Lean name | Status |
| --- | --- | --- |
| Flocchini2017Uniform, Lemma 5.3.6, pp. 61–62 | `halfShort_relay_short_segment`, `halfShort_relay_off_dest`, `halfShort_relay_on_line` | PROVED |

During the singleton relay of Lemma 5.3.6 (Half-disk p. 36), the short mover travels inside the
part of SED/3 in its open half-plane towards the negative endpoint `c - (R/3) v`, the positive
mover travels inward on the positive ray, and every other robot is fixed. The two anchors and the
bound `R` on every robot give the smallest enclosing disk (`halfShort_disk_of_diameter`). Before the
short mover arrives, the configuration is a `HalfShortTransferShape` and `halfShort_transfer_dest`
gives the destinations; afterwards it is a `HalfShortLine` with two points on the negative ray.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- The fixed robots and the initial coefficient of the closest remaining positive robot. -/
structure HalfShortRelayGeometry {n : ℕ} (x : Fin n → P) (v : P)
    (i j : Fin n) (c : P) (R a : ℝ) : Prop where
  unit_axis : ‖v‖ = 1
  radius_pos : 0 < R
  movers_ne : i ≠ j
  positive_start : 0 < a
  left_anchor : ∃ k, k ≠ i ∧ k ≠ j ∧ x k = c - R • v
  right_anchor : ∃ k, k ≠ i ∧ k ≠ j ∧ x k = c + R • v
  fixed_line : ∀ k, k ≠ i → k ≠ j →
    x k = c - R • v ∨ ∃ b : ℝ, a < b ∧ b ≤ R ∧ x k = c + b • v

/-- The part of SED/3 in the turning robot's open half-plane, with its negative endpoint. -/
def halfShortRelayRegion (c v : P) (R side : ℝ) : Set P :=
  {p | dist p c ≤ R / 3 ∧ (0 < side * cross v (p - c) ∨ p = c - (R / 3) • v)}

/-- Positions and pending endpoints relative to the fixed relay geometry. -/
structure HalfShortRelayAt {n : ℕ} {target : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n target)) (s : ℕ) (x : Fin n → P)
    (v : P) (i j : Fin n) (c : P) (R a side : ℝ) : Prop where
  short_pos : r.posAt s i ∈ halfShortRelayRegion c v R side
  short_pending : pcPend r s i ∈ halfShortRelayRegion c v R side
  short_done : r.posAt s i = c - (R / 3) • v → pcPend r s i = c - (R / 3) • v
  positive_pos : r.posAt s j ∈ segment ℝ (c + a • v) (c + (min a (R / 3)) • v)
  positive_pending : pcPend r s j ∈ segment ℝ (r.posAt s j) (c + (min a (R / 3)) • v)
  fixed : ∀ k, k ≠ i → k ≠ j → r.posAt s k = x k ∧ pcPend r s k = r.posAt s k

/-! ## Helpers -/

/-- The cross product with a fixed vector `v` is additive in its second argument: `cross v (p + q) = cross v p + cross v q` for all points `p q`. No hypothesis on `v` is needed. -/
theorem hsr_cross_add (v p q : P) : cross v (p + q) = cross v p + cross v q := by
  simp only [cross, WithLp.ofLp_add, Pi.add_apply]
  ring

/-- Under the convex-combination hypothesis `h : α + β = 1`, the cross product of `v` with the point `α • p + β • q - c` splits as `α * cross v (p - c) + β * cross v (q - c)`. This is the form used to combine the half-plane signs of `p` and `q` for a point on the segment between them. -/
theorem hsr_cross_comb (v p q c : P) {α β : ℝ} (h : α + β = 1) :
    cross v (α • p + β • q - c) = α * cross v (p - c) + β * cross v (q - c) := by
  have hc : α • p + β • q - c = α • (p - c) + β • (q - c) := by
    obtain rfl : β = 1 - α := by linarith
    module
  rw [hc, hsr_cross_add, rif_cross_smul, rif_cross_smul]

/-- A point `z` in the segment from `c + a • v` to `c + b • v` (hypothesis `hz`) is written on the same principal line as `z = c + (α * a + β * b) • v` for some `α β` with `0 ≤ α`, `0 ≤ β` and `α + β = 1`. The coefficient `α * a + β * b` is the convex combination of the endpoint coefficients. -/
theorem hsr_seg_line {c v z : P} {a b : ℝ} (hz : z ∈ segment ℝ (c + a • v) (c + b • v)) :
    ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ α + β = 1 ∧ z = c + (α * a + β * b) • v := by
  obtain ⟨α, β, hα, hβ, hab, rfl⟩ := hz
  refine ⟨α, β, hα, hβ, hab, ?_⟩
  obtain rfl : β = 1 - α := by linarith
  module

/-- A unit vector `v` (hypothesis `hv : ‖v‖ = 1`) is nonzero: `v ≠ 0`. -/
theorem hsr_ne_zero {v : P} (hv : ‖v‖ = 1) : v ≠ 0 := by
  intro h
  rw [h, norm_zero] at hv
  norm_num at hv

/-- For a unit vector `v` (hypothesis `hv : ‖v‖ = 1`), equality of two points on the line through `c` in direction `v`, namely `h : c + a • v = c + b • v`, forces equality of their coefficients: `a = b`. -/
theorem hsr_coef {c v : P} (hv : ‖v‖ = 1) {a b : ℝ} (h : c + a • v = c + b • v) : a = b := by
  by_contra hne
  exact hsd_ne (hsr_ne_zero hv) hne h

/-- The left anchor `c - R • v` is the point of coefficient `-R` on the principal line: `c - R • v = c + (-R) • v` for all `c v` and all `R`. -/
theorem hsr_left (c v : P) (R : ℝ) : c - R • v = c + (-R) • v := by
  rw [neg_smul, ← sub_eq_add_neg]

/-- Membership in the configuration at step `s` of the run `r` is membership among robot positions: `y ∈ cfgAt r s` iff there is a robot index `k` with `r.posAt s k = y`. -/
theorem hsr_mem_cfg {n : ℕ} {target : View .none → P}
    {r : PlaneEventRun axes_async (localAlgo n target)} {s : ℕ} {y : P} :
    y ∈ cfgAt r s ↔ ∃ k, r.posAt s k = y := by
  unfold cfgAt
  simp only [Finset.mem_image, Finset.mem_univ, true_and]

/-- From the relay geometry `hG : HalfShortRelayGeometry x v i j c R a`, the initial coefficient `a` of the closest remaining positive robot is strictly below the radius: `a < R`. The proof uses the right anchor `c + R • v` from `hG` together with `hG.fixed_line` for that anchor robot. -/
theorem hsr_a_lt {n : ℕ} {x : Fin n → P} {v : P} {i j : Fin n} {c : P} {R a : ℝ}
    (hG : HalfShortRelayGeometry x v i j c R a) : a < R := by
  obtain ⟨k, hki, hkj, hxk⟩ := hG.right_anchor
  rcases hG.fixed_line k hki hkj with h | ⟨b, hab, _, hb⟩
  · rw [hxk, hsr_left] at h
    have := hsr_coef hG.unit_axis h
    linarith [hG.radius_pos]
  · rw [hxk] at hb
    have := hsr_coef hG.unit_axis hb
    linarith

/-- Every robot other than the short mover is on the principal line: the positive mover at
coefficient `t ∈ [min a (R/3), a]`, the others at `-R` or beyond `a`. -/
theorem hsr_coefs {n : ℕ} {target : View .none → P}
    {r : PlaneEventRun axes_async (localAlgo n target)} {s : ℕ} {x : Fin n → P}
    {v : P} {i j : Fin n} {c : P} {R a side : ℝ}
    (hG : HalfShortRelayGeometry x v i j c R a)
    (hAt : HalfShortRelayAt r s x v i j c R a side) :
    ∃ t : ℝ, min a (R / 3) ≤ t ∧ t ≤ a ∧ r.posAt s j = c + t • v ∧
      ∀ k, k ≠ i → ∃ b : ℝ, r.posAt s k = c + b • v ∧
        (b = -R ∨ (k = j ∧ b = t) ∨ (k ≠ j ∧ t < b ∧ b ≤ R)) := by
  obtain ⟨α, β, hα, hβ, hab, h⟩ := hsr_seg_line hAt.positive_pos
  have hm : min a (R / 3) ≤ a := min_le_left _ _
  obtain rfl : β = 1 - α := by linarith
  refine ⟨α * a + (1 - α) * min a (R / 3), by nlinarith [mul_nonneg hα (sub_nonneg.2 hm)],
    by nlinarith [mul_nonneg hβ (sub_nonneg.2 hm)], h, fun k hki => ?_⟩
  by_cases hkj : k = j
  · exact ⟨_, by rw [hkj, h], Or.inr (Or.inl ⟨hkj, rfl⟩)⟩
  rw [(hAt.fixed k hki hkj).1]
  rcases hG.fixed_line k hki hkj with h' | ⟨b, hab', hbR, hb⟩
  · exact ⟨-R, by rw [h', hsr_left], Or.inl rfl⟩
  · refine ⟨b, hb, Or.inr (Or.inr ⟨hkj, ?_, hbR⟩)⟩
    nlinarith [mul_nonneg hβ (sub_nonneg.2 hm)]

/-- The two anchors and the bound for every robot give the smallest enclosing disk. -/
theorem hsr_disk {n : ℕ} {target : View .none → P}
    {r : PlaneEventRun axes_async (localAlgo n target)} {s : ℕ} {x : Fin n → P}
    {v : P} {i j : Fin n} {c : P} {R a side : ℝ}
    (hG : HalfShortRelayGeometry x v i j c R a)
    (hAt : HalfShortRelayAt r s x v i j c R a side) :
    center (cfgAt r s) = c ∧ radius (cfgAt r s) = R := by
  have hv := hG.unit_axis
  have hR := hG.radius_pos
  have haR := hsr_a_lt hG
  obtain ⟨t, hmt, hta, -, hcoef⟩ := hsr_coefs hG hAt
  have ht0 : 0 < t := lt_of_lt_of_le (lt_min hG.positive_start (by linarith)) hmt
  obtain ⟨kl, hli, hlj, hxl⟩ := hG.left_anchor
  obtain ⟨kr, hri, hrj, hxr⟩ := hG.right_anchor
  refine halfShort_disk_of_diameter hv hR ?_ ?_ ?_
  · rw [← hxl, ← (hAt.fixed kl hli hlj).1]
    exact hsr_mem_cfg.2 ⟨kl, rfl⟩
  · rw [← hxr, ← (hAt.fixed kr hri hrj).1]
    exact hsr_mem_cfg.2 ⟨kr, rfl⟩
  · intro y hy
    obtain ⟨k, rfl⟩ := hsr_mem_cfg.1 hy
    by_cases hki : k = i
    · obtain ⟨hid, -⟩ := hAt.short_pos
      rw [hki]
      linarith
    obtain ⟨b, hb, h⟩ := hcoef k hki
    rw [hb, hs_dist_line _ _ _ hv]
    rcases h with h | ⟨-, h⟩ | ⟨-, h1, h2⟩
    · exact le_of_eq (by rw [h, abs_neg, abs_of_pos hR])
    · rw [h, abs_of_pos ht0]
      linarith
    · rw [abs_of_pos (by linarith)]
      exact h2

/-- A robot other than the two movers is never closest on the positive ray. -/
theorem hsr_not_closest {n : ℕ} {target : View .none → P}
    {r : PlaneEventRun axes_async (localAlgo n target)} {s : ℕ} {x : Fin n → P}
    {v : P} {i j : Fin n} {c : P} {R a side : ℝ}
    (hG : HalfShortRelayGeometry x v i j c R a)
    (hAt : HalfShortRelayAt r s x v i j c R a side) {k : Fin n} (hki : k ≠ i) (hkj : k ≠ j) :
    ¬ ClosestIn (cfgAt r s) (rayPts (cfgAt r s) v 1) (r.posAt s k) := by
  have hv := hG.unit_axis
  have hR := hG.radius_pos
  obtain ⟨hc, -⟩ := hsr_disk hG hAt
  obtain ⟨t, hmt, -, ht, hcoef⟩ := hsr_coefs hG hAt
  have ht0 : 0 < t := lt_of_lt_of_le (lt_min hG.positive_start (by linarith)) hmt
  rintro ⟨hkp, hmin⟩
  have hjp : r.posAt s j ∈ rayPts (cfgAt r s) v 1 :=
    (hst_pos_ray hv).2 ⟨hsr_mem_cfg.2 ⟨j, rfl⟩, t, ht0, by rw [hc]; exact ht⟩
  have hd := hmin _ hjp
  obtain ⟨-, b', hb'0, hb'⟩ := (hst_pos_ray hv).1 hkp
  obtain ⟨b, hb, hcase⟩ := hcoef k hki
  rw [hc, hb] at hb'
  have hbb := hsr_coef hv hb'
  rw [hc, hb, ht, hs_dist_line _ _ _ hv, hs_dist_line _ _ _ hv, abs_of_pos ht0] at hd
  rcases hcase with h | ⟨h, -⟩ | ⟨-, h, -⟩
  · linarith
  · exact hkj h
  · linarith [le_abs_self b]

/-! ## Main statements -/

/-- The relay region `halfShortRelayRegion c v R side` is convex along segments: if the endpoints `p` and `q` lie in it (hypotheses `hp` and `hq`) and `z` lies in the segment from `p` to `q` (hypothesis `hz`), then `z` also lies in the region. Moreover, if `p` is not the negative endpoint `c - (R / 3) • v` and `z` is that endpoint, then `q` is that endpoint too: the negative endpoint can be reached from `p` only by going all the way to `q`. -/
theorem halfShort_relay_short_segment {c v p q z : P} {R side : ℝ}
    (hp : p ∈ halfShortRelayRegion c v R side)
    (hq : q ∈ halfShortRelayRegion c v R side) (hz : z ∈ segment ℝ p q) :
    z ∈ halfShortRelayRegion c v R side ∧
      (p ≠ c - (R / 3) • v → z = c - (R / 3) • v → q = c - (R / 3) • v) := by
  simp only [halfShortRelayRegion, Set.mem_ofPred_eq] at hp hq ⊢
  obtain ⟨hpd, hp'⟩ := hp
  obtain ⟨hqd, hq'⟩ := hq
  have hce : cross v (c - (R / 3) • v - c) = 0 := by
    rw [sub_sub_cancel_left, ← neg_smul, rif_cross_smul]
    simp only [cross]
    ring
  have hzd : dist z c ≤ R / 3 :=
    Metric.mem_closedBall.1 ((convex_closedBall c (R / 3)).segment_subset
      (Metric.mem_closedBall.2 hpd) (Metric.mem_closedBall.2 hqd) hz)
  have hpn : 0 ≤ side * cross v (p - c) := by
    rcases hp' with h | h
    · exact h.le
    · rw [h, hce, mul_zero]
  have hqn : 0 ≤ side * cross v (q - c) := by
    rcases hq' with h | h
    · exact h.le
    · rw [h, hce, mul_zero]
  obtain ⟨α, β, hα, hβ, hab, rfl⟩ := hz
  have hlin : side * cross v (α • p + β • q - c) =
      α * (side * cross v (p - c)) + β * (side * cross v (q - c)) := by
    rw [hsr_cross_comb v p q c hab]
    ring
  refine ⟨⟨hzd, ?_⟩, ?_⟩
  · rcases eq_or_lt_of_le hα with hα0 | hα0
    · subst hα0
      obtain rfl : β = 1 := by linarith
      rw [zero_smul, one_smul, zero_add]
      exact hq'
    rcases eq_or_lt_of_le hβ with hβ0 | hβ0
    · subst hβ0
      obtain rfl : α = 1 := by linarith
      rw [zero_smul, one_smul, add_zero]
      exact hp'
    rcases hp' with hp' | hp'
    · left
      rw [hlin]
      linarith [mul_pos hα0 hp', mul_nonneg hβ hqn]
    · rcases hq' with hq' | hq'
      · left
        rw [hlin]
        linarith [mul_nonneg hα hpn, mul_pos hβ0 hq']
      · right
        rw [hp', hq', ← add_smul, hab, one_smul]
  · intro hpe hze
    by_contra hqe
    have hp0 : 0 < side * cross v (p - c) := hp'.resolve_right hpe
    have hq0 : 0 < side * cross v (q - c) := hq'.resolve_right hqe
    have h0 : side * cross v (α • p + β • q - c) = 0 := by rw [hze, hce, mul_zero]
    rw [hlin] at h0
    rcases eq_or_lt_of_le hα with hα0 | hα0
    · rw [← hα0, zero_mul, zero_add, show β = 1 by linarith, one_mul] at h0
      linarith
    · linarith [mul_pos hα0 hp0, mul_nonneg hβ hq0.le]

/-- Before the short mover arrives, the generated destinations are the relay destinations. Under `5 ≤ n` (hypothesis `hn`), injectivity of `r.posAt s` (hypothesis `hI`), the geometry `hG` and the time-`s` state `hAt`, and `hoff : r.posAt s i ≠ c - (R / 3) • v` for the short mover `i`: the short mover's destination set is exactly `{c - (R / 3) • v}`, the positive mover `j`'s destination set is contained in the segment from `r.posAt s j` to `c + (min a (R / 3)) • v`, and every other robot `k` (with `k ≠ i` and `k ≠ j`) has destination set `{r.posAt s k}`, so it stays put. -/
theorem halfShort_relay_off_dest {n : ℕ} (hn : 5 ≤ n)
    (W : WalkerRule) (Fs : FinishRule) (Cr : CritRule) {target : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n target)) {s : ℕ} {x : Fin n → P}
    {v : P} {i j : Fin n} {c : P} {R a side : ℝ}
    (hI : Function.Injective (r.posAt s))
    (hG : HalfShortRelayGeometry x v i j c R a)
    (hAt : HalfShortRelayAt r s x v i j c R a side)
    (hoff : r.posAt s i ≠ c - (R / 3) • v) :
    genDest W Fs Cr (cfgAt r s) (r.posAt s i) = {c - (R / 3) • v} ∧
      genDest W Fs Cr (cfgAt r s) (r.posAt s j) ⊆
        segment ℝ (r.posAt s j) (c + (min a (R / 3)) • v) ∧
      (∀ k, k ≠ i → k ≠ j → genDest W Fs Cr (cfgAt r s) (r.posAt s k) = {r.posAt s k}) := by
  have hv := hG.unit_axis
  have hR := hG.radius_pos
  obtain ⟨hc, hrad⟩ := hsr_disk hG hAt
  obtain ⟨t, hmt, hta, ht, hcoef⟩ := hsr_coefs hG hAt
  have ht0 : 0 < t := lt_of_lt_of_le (lt_min hG.positive_start (by linarith)) hmt
  obtain ⟨hid, hix⟩ := hAt.short_pos
  have hcross : cross v (r.posAt s i - c) ≠ 0 := by
    rcases hix with h | h
    · intro h0
      rw [h0, mul_zero] at h
      exact lt_irrefl _ h
    · exact absurd h hoff
  have hmem : ∀ k, r.posAt s k ∈ cfgAt r s := fun k => hsr_mem_cfg.2 ⟨k, rfl⟩
  have hL : c - R • v ∈ cfgAt r s := by
    obtain ⟨kl, hli, hlj, hxl⟩ := hG.left_anchor
    rw [← hxl, ← (hAt.fixed kl hli hlj).1]
    exact hmem kl
  have hE : c + R • v ∈ cfgAt r s := by
    obtain ⟨kr, hri, hrj, hxr⟩ := hG.right_anchor
    rw [← hxr, ← (hAt.fixed kr hri hrj).1]
    exact hmem kr
  have hshape : HalfShortTransferShape (cfgAt r s) v (r.posAt s i) := by
    refine ⟨hv, by rw [hrad]; exact hR, by rw [hc, hrad]; exact hL, by rw [hc, hrad]; exact hE,
      hmem i, by rw [hc]; exact hcross, by unfold InSED3; rw [hc, hrad]; exact hid, ?_, ?_, ?_⟩
    · intro y hy hyx
      obtain ⟨k, rfl⟩ := hsr_mem_cfg.1 hy
      have hki : k ≠ i := by
        rintro rfl
        exact hyx rfl
      obtain ⟨b, hb, -⟩ := hcoef k hki
      exact ⟨b, by rw [hc, hb]⟩
    · intro hcen
      unfold IsCentral at hcen
      rw [hc] at hcen
      obtain ⟨k, hk⟩ := hsr_mem_cfg.1 hcen
      by_cases hki : k = i
      · apply hcross
        rw [← hki, hk, sub_self, ← zero_smul ℝ (0 : P), rif_cross_smul, zero_mul]
      · obtain ⟨b, hb, h⟩ := hcoef k hki
        have h0 : c + (0 : ℝ) • v = c + b • v := by rw [zero_smul, add_zero, ← hb, hk]
        have := hsr_coef hv h0
        rcases h with h | ⟨-, h⟩ | ⟨-, h, -⟩ <;> linarith
    · ext z
      rw [Finset.mem_singleton, hc, hrad]
      unfold rayPts
      rw [Finset.mem_filter, hc]
      constructor
      · rintro ⟨hzS, hzc, hzd⟩
        obtain ⟨k, rfl⟩ := hsr_mem_cfg.1 hzS
        by_cases hki : k = i
        · rw [hki] at hzc
          exact absurd hzc hcross
        obtain ⟨b, hb, h⟩ := hcoef k hki
        rw [hb, hst_dot_axis _ _ hv] at hzd
        rw [hb, hsr_left]
        rcases h with h | ⟨-, h⟩ | ⟨-, h, -⟩
        · rw [h]
        · linarith
        · linarith
      · rintro rfl
        refine ⟨hL, ?_, ?_⟩
        · rw [hsr_left]
          exact hst_cross_axis _ _ _
        · rw [hsr_left, hst_dot_axis _ _ hv]
          linarith
  have hcard : 5 ≤ (cfgAt r s).card := by
    unfold cfgAt
    rw [Finset.card_image_of_injective _ hI, Finset.card_univ, Fintype.card_fin]
    exact hn
  refine ⟨?_, ?_, ?_⟩
  · rw [halfShort_transfer_dest hcard hshape W Fs Cr (hmem i), ite_eq_left rfl, hc, hrad]
  · have hji : r.posAt s j ≠ r.posAt s i := fun h => hG.movers_ne (hI h).symm
    rw [halfShort_transfer_dest hcard hshape W Fs Cr (hmem j), ite_eq_right hji]
    split_ifs with hC
    · rw [Set.singleton_subset_iff, hc, hrad]
      have ht3 : R / 3 < t := by
        have h3 := hC.2
        unfold InSED3 at h3
        rw [hc, hrad, ht, hs_dist_line _ _ _ hv, abs_of_pos ht0] at h3
        exact not_le.1 h3
      rw [min_eq_right (by linarith : R / 3 ≤ a)]
      exact right_mem_segment _ _ _
    · rw [Set.singleton_subset_iff]
      exact left_mem_segment _ _ _
  · intro k hki hkj
    have hki' : r.posAt s k ≠ r.posAt s i := fun h => hki (hI h)
    rw [halfShort_transfer_dest hcard hshape W Fs Cr (hmem k), ite_eq_right hki',
      ite_eq_right (fun hC => hsr_not_closest hG hAt hki hkj hC.1)]

/-- Once the short mover has arrived, the configuration is on the principal line. Under the geometry `hG`, the time-`s` state `hAt` and `hon : r.posAt s i = c - (R / 3) • v`: `cfgAt r s` is a `HalfShortLine` with parameter `2` for direction `v`, and no robot other than the positive mover `j` (that is, every `k` with `k ≠ j`) is closest among the configuration points on the positive ray `rayPts (cfgAt r s) v 1`. -/
theorem halfShort_relay_on_line {n : ℕ} {target : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n target)) {s : ℕ} {x : Fin n → P}
    {v : P} {i j : Fin n} {c : P} {R a side : ℝ}
    (hG : HalfShortRelayGeometry x v i j c R a)
    (hAt : HalfShortRelayAt r s x v i j c R a side)
    (hon : r.posAt s i = c - (R / 3) • v) :
    HalfShortLine (cfgAt r s) v 2 ∧
      (∀ k, k ≠ j → ¬ ClosestIn (cfgAt r s) (rayPts (cfgAt r s) v 1) (r.posAt s k)) := by
  have hv := hG.unit_axis
  have hR := hG.radius_pos
  have hv0 := hsr_ne_zero hv
  obtain ⟨hc, hrad⟩ := hsr_disk hG hAt
  obtain ⟨t, hmt, -, ht, hcoef⟩ := hsr_coefs hG hAt
  have ht0 : 0 < t := lt_of_lt_of_le (lt_min hG.positive_start (by linarith)) hmt
  have hall : ∀ k, ∃ b : ℝ, r.posAt s k = c + b • v ∧ (b = -R ∨ b = -(R / 3) ∨ 0 < b) := by
    intro k
    by_cases hki : k = i
    · exact ⟨-(R / 3), by rw [hki, hon, hsr_left], Or.inr (Or.inl rfl)⟩
    obtain ⟨b, hb, h⟩ := hcoef k hki
    refine ⟨b, hb, ?_⟩
    rcases h with h | ⟨-, h⟩ | ⟨-, h, -⟩
    · exact Or.inl h
    · exact Or.inr (Or.inr (by linarith))
    · exact Or.inr (Or.inr (by linarith))
  have hmem : ∀ k, r.posAt s k ∈ cfgAt r s := fun k => hsr_mem_cfg.2 ⟨k, rfl⟩
  have hL : c - R • v ∈ cfgAt r s := by
    obtain ⟨kl, hli, hlj, hxl⟩ := hG.left_anchor
    rw [← hxl, ← (hAt.fixed kl hli hlj).1]
    exact hmem kl
  have hE : c + R • v ∈ cfgAt r s := by
    obtain ⟨kr, hri, hrj, hxr⟩ := hG.right_anchor
    rw [← hxr, ← (hAt.fixed kr hri hrj).1]
    exact hmem kr
  have hI3 : c - (R / 3) • v ∈ cfgAt r s := by
    rw [← hon]
    exact hmem i
  have hneg : rayPts (cfgAt r s) v (-1) = {c - R • v, c - (R / 3) • v} := by
    ext z
    rw [Finset.mem_insert, Finset.mem_singleton]
    unfold rayPts
    rw [Finset.mem_filter, hc]
    constructor
    · rintro ⟨hzS, -, hzd⟩
      obtain ⟨k, rfl⟩ := hsr_mem_cfg.1 hzS
      obtain ⟨b, hb, h⟩ := hall k
      rw [hb, hst_dot_axis _ _ hv] at hzd
      rw [hb, hsr_left, hsr_left]
      rcases h with h | h | h
      · left
        rw [h]
      · right
        rw [h]
      · linarith
    · rintro (rfl | rfl)
      · refine ⟨hL, ?_, ?_⟩
        · rw [hsr_left]
          exact hst_cross_axis _ _ _
        · rw [hsr_left, hst_dot_axis _ _ hv]
          linarith
      · refine ⟨hI3, ?_, ?_⟩
        · rw [hsr_left]
          exact hst_cross_axis _ _ _
        · rw [hsr_left, hst_dot_axis _ _ hv]
          linarith
  have hne : c - R • v ≠ c - (R / 3) • v := by
    rw [hsr_left, hsr_left]
    exact hsd_ne hv0 (by intro h; linarith)
  refine ⟨⟨hv, by rw [hrad]; exact hR, by rw [hc, hrad]; exact hL, by rw [hc, hrad]; exact hE,
    ?_, ?_, by rw [hneg, Finset.card_pair hne], Or.inr rfl⟩, ?_⟩
  · intro y hy
    obtain ⟨k, rfl⟩ := hsr_mem_cfg.1 hy
    obtain ⟨b, hb, -⟩ := hall k
    exact ⟨b, by rw [hc, hb]⟩
  · intro hcen
    unfold IsCentral at hcen
    rw [hc] at hcen
    obtain ⟨k, hk⟩ := hsr_mem_cfg.1 hcen
    obtain ⟨b, hb, h⟩ := hall k
    have h0 : c + (0 : ℝ) • v = c + b • v := by rw [zero_smul, add_zero, ← hb, hk]
    have := hsr_coef hv h0
    rcases h with h | h | h <;> linarith
  · intro k hkj hcl
    by_cases hki : k = i
    · obtain ⟨hkp, -⟩ := hcl
      obtain ⟨-, b', hb'0, hb'⟩ := (hst_pos_ray hv).1 hkp
      rw [hki, hon, hc, hsr_left] at hb'
      have := hsr_coef hv hb'
      linarith
    · exact hsr_not_closest hG hAt hki hkj hcl

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
