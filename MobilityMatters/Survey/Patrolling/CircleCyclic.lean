module

public import MobilityMatters.Survey.Patrolling.CircleLower
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-!
# The cyclic strategy with `k` robots

[Czyzowicz2011Patrolling, Theorem 2] with equal speeds: `k` robots of speed `v`, equally
spaced on the circle of circumference `L` and all moving counterclockwise, have idle time
`L / (k v)`; by Proposition 2 (`CircleLower.idle_lower`) no `k` robots of speed `v` do
better.  Both halves are proved for trajectories (`cyclic_equal_speeds_optimal`), and the
upper half is the row `obligation_Czyzowicz2011Patrolling_circle_0` on `model_circle`
(`cyclicKStrategy`: the `k` robots move at the slowest speed of the team).

The row needs the robots to start at points of the fence the algorithm chooses, as the paper's
traversal algorithms do (Definitions 1 and 2): `model_circle` is assembled by
`assemblePatrol` since G-P1 (12 Nov 2026).  Before, every robot started at the instance's start,
and `startup_lower` / `startup_gap_equal_speeds` (kept, stated for such strategies) show why
that made the cyclic idle time unattainable for `k ≥ 4`.
-/

noncomputable section

namespace MobilityMatters.Survey.Patrolling.CircleCyclic

open MobilityMatters.Assemble.Search
open MobilityMatters.Formalization
open MobilityMatters.Search
open MobilityMatters.Assemble.Search.Assumptions
open MobilityMatters.Survey.Patrolling.Models
open MobilityMatters.Survey.Patrolling.Circle
open MobilityMatters.Survey.Patrolling.CircleLower
open Classical

/-! ## The `k` robots of the cyclic strategy -/

/-- Robot `i` of `k`: it starts at the angle `θ₀ + (2π/k) i` and moves counterclockwise at
speed `v` on the circle of circumference `L`. -/
def cyclicK (L v θ₀ : ℝ) (k : ℕ) (i : Fin k) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  fencePoint L (θ₀ + 2 * Real.pi / k * (i : ℝ) + v / (L / (2 * Real.pi)) * t)

/-- Every robot of `cyclicK` respects the speed bound `v`: for a circle of positive length `L` and `0 ≤ v`, the chord between its positions at times `s ≤ t` is at most `v (t - s)`, since it moves along the arc at angular speed `v / ρ` with `ρ = L / (2π)`. -/
lemma cyclicK_speed {L v : ℝ} (hL : 0 < L) (hv : 0 ≤ v) (θ₀ : ℝ) (k : ℕ) (i : Fin k) :
    SpeedBounded v (cyclicK L v θ₀ k i) := by
  intro s t _ hst
  set ρ : ℝ := L / (2 * Real.pi)
  have hρ : 0 < ρ := by positivity
  have h := dist_fencePoint_le hL.le (θ₀ + 2 * Real.pi / k * (i : ℝ) + v / ρ * s)
    (θ₀ + 2 * Real.pi / k * (i : ℝ) + v / ρ * t)
  have habs : |(θ₀ + 2 * Real.pi / k * (i : ℝ) + v / ρ * s) -
      (θ₀ + 2 * Real.pi / k * (i : ℝ) + v / ρ * t)| = v / ρ * (t - s) := by
    have : (θ₀ + 2 * Real.pi / k * (i : ℝ) + v / ρ * s) -
        (θ₀ + 2 * Real.pi / k * (i : ℝ) + v / ρ * t) = -(v / ρ * (t - s)) := by ring
    rw [this, abs_neg, abs_of_nonneg (mul_nonneg (div_nonneg hv hρ.le) (sub_nonneg.mpr hst))]
  rw [habs] at h
  unfold cyclicK
  calc _ ≤ ρ * (v / ρ * (t - s)) := h
    _ = v * (t - s) := by field_simp

/-- Every robot of `cyclicK` moves one way (`OneWayMovement`): its position is `fencePoint L` of an angle that is nondecreasing in time (the robot moves counterclockwise), for `0 < L` and `0 ≤ v`. -/
lemma cyclicK_oneWay {L v : ℝ} (hL : 0 < L) (hv : 0 ≤ v) (θ₀ : ℝ) (k : ℕ) (i : Fin k) :
    OneWayMovement L (cyclicK L v θ₀ k i) := by
  refine ⟨fun t => θ₀ + 2 * Real.pi / k * (i : ℝ) + v / (L / (2 * Real.pi)) * t, ?_,
    fun t _ => rfl⟩
  intro a _ b _ hab
  have hω : 0 ≤ v / (L / (2 * Real.pi)) := by positivity
  have := mul_le_mul_of_nonneg_left hab hω
  simp only
  linarith

/-- Every position of every robot of `cyclicK` lies on the circle `circlePlane L`, for `0 ≤ L`. -/
lemma cyclicK_mem {L v : ℝ} (hL : 0 ≤ L) (θ₀ : ℝ) (k : ℕ) (i : Fin k) (t : ℝ) :
    cyclicK L v θ₀ k i t ∈ circlePlane L :=
  fencePoint_mem_circlePlane hL _

/-- **[Czyzowicz2011Patrolling, Theorem 2], equal speeds**: `k` robots of speed `v`, equally
spaced and moving the same way, patrol the circle of circumference `L` with idle time
`L / (k v)`. -/
theorem cyclicK_idle {L v : ℝ} (hL : 0 < L) (hv : 0 < v) {k : ℕ} (hk : 0 < k) (θ₀ : ℝ) :
    Idle (cyclicK L v θ₀ k) (circlePlane L) (L / (k * v)) := by
  intro y hy s _
  obtain ⟨α, hα⟩ := angle_exists hy
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  set ρ : ℝ := L / (2 * Real.pi) with hρ
  have hρpos : 0 < ρ := by positivity
  set ω : ℝ := v / ρ with hω
  set T : ℝ := L / (k * v) with hT
  set a : ℝ := 2 * Real.pi / k with ha
  have hapos : 0 < a := by positivity
  set u : ℝ := (α - (θ₀ + ω * s)) / a with hu
  set n : ℤ := ⌊u⌋ with hn
  set fr : ℝ := Int.fract u with hfr
  set r : ℤ := n % (k : ℤ) with hr
  set q : ℤ := n / (k : ℤ) with hq
  have hkZ : (0 : ℤ) < k := by exact_mod_cast hk
  have hr0 : 0 ≤ r := Int.emod_nonneg _ hkZ.ne'
  have hrk : r < k := Int.emod_lt_of_pos _ hkZ
  have hrnat : r.toNat < k := by omega
  let i : Fin k := ⟨r.toNat, hrnat⟩
  have hiR : ((i : ℕ) : ℝ) = (r : ℝ) := by
    change ((r.toNat : ℕ) : ℝ) = (r : ℝ)
    have : ((r.toNat : ℕ) : ℤ) = r := Int.toNat_of_nonneg hr0
    exact_mod_cast this
  have hTpos : 0 < T := by positivity
  refine ⟨i, s + fr * T, ⟨?_, ?_⟩, ?_⟩
  · have := mul_nonneg (Int.fract_nonneg u) hTpos.le
    linarith
  · have : fr * T ≤ T := by
      have h1 := (Int.fract_lt_one u).le
      nlinarith
    linarith
  · have H1 : ω * T - a = 0 := by
      rw [hω, hT, ha, hρ]; field_simp; ring
    have H2 : u * a - (α - (θ₀ + ω * s)) = 0 := by
      rw [hu]; field_simp; ring
    have H3 : fr - (u - n) = 0 := by
      rw [hfr, Int.fract]; ring
    have H4 : (n : ℝ) - (r + k * q) = 0 := by
      have : r + (k : ℤ) * q = n := Int.emod_add_mul_ediv n k
      have : (r : ℝ) + (k : ℝ) * q = n := by exact_mod_cast this
      linarith
    have H5 : a * k - 2 * Real.pi = 0 := by
      rw [ha]; field_simp; ring
    have key : θ₀ + a * (r : ℝ) + ω * (s + fr * T) = α + ((-q : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast
      linear_combination fr * H1 + H2 + a * H3 - a * H4 - (q : ℝ) * H5
    unfold cyclicK
    change fencePoint L (θ₀ + a * ((i : ℕ) : ℝ) + ω * (s + fr * T)) = y
    rw [hiR, key, fencePoint_add_period, ← hα]

/-- **[Czyzowicz2011Patrolling, Theorem 2 and Proposition 2], equal speeds, both halves**: the
cyclic strategy patrols the circle of circumference `L` with `k` robots of speed `v`, moving
one way at speed at most `v`, with idle time `L / (k v)`; and no `k` robots of speed `v`, in
any motion (either direction, any start), have a smaller idle time. -/
theorem cyclic_equal_speeds_optimal {L v : ℝ} (hL : 0 < L) (hv : 0 < v) {k : ℕ} (hk : 0 < k)
    (θ₀ : ℝ) :
    ((∀ i, SpeedBounded v (cyclicK L v θ₀ k i)) ∧ (∀ i, OneWayMovement L (cyclicK L v θ₀ k i)) ∧
      (∀ i t, cyclicK L v θ₀ k i t ∈ circlePlane L) ∧
      Idle (cyclicK L v θ₀ k) (circlePlane L) (L / (k * v))) ∧
    ∀ (γ : Fin k → ℝ → EuclideanSpace ℝ (Fin 2)) (T : ℝ),
      (∀ i, SpeedBounded v (γ i)) → Idle γ (circlePlane L) T → L / (k * v) ≤ T := by
  refine ⟨⟨fun i => cyclicK_speed hL hv.le θ₀ k i, fun i => cyclicK_oneWay hL hv.le θ₀ k i,
    fun i t => cyclicK_mem hL.le θ₀ k i t, cyclicK_idle hL hv hk θ₀⟩, ?_⟩
  intro γ T hγ hidle
  have := idle_lower hk hL.le γ (fun _ => v) (fun _ => hv) hγ hidle
  simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using this

/-! ## Why the common start had to go (G-P1)

Stated for a strategy whose robots all start at the instance's start (the admissibility of
`model_circle` before G-P1), and that moves within the speeds of the variant (since 13 Nov 2026
the two conditions are the hypotheses, over the parts of `circle`; the old form, with
`Admissible axes_circle`, is in `Assemble/Search/RestateCheckCleanup.lean`, moved there from
`Survey/Patrolling/Engine.lean` on 16 Nov 2026). -/

/-- **The start-up bound of a common start**: if every robot starts at the instance's start,
the antipode of the start (chord `L / π`) is reached in the first window by some robot `i` only
if `L / π ≤ v_i T`. -/
theorem startup_lower (alg : SearchStrategy)
    (hstart0 : ∀ w, Compose.WellFormed parts_circle w → Goal.commonStart alg w)
    (hspeed : ∀ w, Compose.WellFormed parts_circle w → parts_circle.speeds.ok alg w)
    (w : SearchInstance) (hw : Compose.WellFormed parts_circle w) (hL : 0 < w.len) {T : ℝ}
    (hidle : Idle (alg.γ w alg.coins) w.fence T) :
    ∃ i : Fin alg.k, w.len / Real.pi ≤ w.speeds i * T := by
  have hdom := circle_domain (P := parts_circle) rfl hw
  have hfence : w.fence = circlePlane w.len := by rw [hdom.2.1, hdom.1]
  have hstart := hdom.2.2
  have hnorm : ‖w.start‖ = w.len / (2 * Real.pi) := by
    have := hstart
    rw [circlePlane, Metric.mem_sphere, dist_eq_norm, sub_zero] at this
    exact this
  have hanti : -w.start ∈ circlePlane w.len := by
    rw [circlePlane, Metric.mem_sphere, dist_eq_norm, sub_zero, norm_neg, hnorm]
  rw [hfence] at hidle
  obtain ⟨i, t, ht, hti⟩ := hidle _ hanti 0 le_rfl
  refine ⟨i, ?_⟩
  have h0 : alg.γ w alg.coins i 0 = w.start := hstart0 w hw alg.coins i
  have hsp : parts_circle.speeds.ok alg w := hspeed w hw
  obtain ⟨hpos, hγ⟩ := hsp
  have hd := hγ i 0 t le_rfl ht.1
  rw [h0, hti] at hd
  have hdist : dist w.start (-w.start) = w.len / Real.pi := by
    rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ, norm_smul, hnorm]
    have := Real.pi_pos
    rw [Real.norm_eq_abs, abs_of_pos two_pos]
    field_simp
  rw [hdist] at hd
  have ht2 : t ≤ T := by simpa using ht.2
  have hvi := hpos i
  simp only at hvi hd
  nlinarith

/-- **The gap of a common start**: with `k ≥ 4` robots of one speed `v` on a circle of positive
length, every common-start strategy that patrols with idle time `T` has `T > L / Σ_{i<k} v_i`,
the idle time of the paper's cyclic strategy. -/
theorem startup_gap_equal_speeds (alg : SearchStrategy)
    (hstart0 : ∀ w, Compose.WellFormed parts_circle w → Goal.commonStart alg w)
    (hspeed : ∀ w, Compose.WellFormed parts_circle w → parts_circle.speeds.ok alg w)
    (w : SearchInstance) (hw : Compose.WellFormed parts_circle w) (hL : 0 < w.len) (hk : 4 ≤ w.k)
    {v : ℝ} (hv : ∀ i, w.speeds i = v) {T : ℝ} (hidle : Idle (alg.γ w alg.coins) w.fence T) :
    w.len / ∑ i ∈ Finset.range w.k, w.speeds i < T := by
  obtain ⟨i, hi⟩ := startup_lower alg hstart0 hspeed w hw hL hidle
  have hvpos : 0 < v := by
    rw [← hv 0]; exact speeds_pos (P := parts_circle) rfl hw 0
  rw [hv] at hi
  have hsum : ∑ i ∈ Finset.range w.k, w.speeds i = w.k * v := by
    simp [hv, Finset.sum_const, Finset.card_range]
  rw [hsum]
  have hkR : (4 : ℝ) ≤ w.k := by exact_mod_cast hk
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_lt_four
  have h1 : w.len / (w.k * v) < w.len / (Real.pi * v) := by
    apply div_lt_div_of_pos_left hL (by positivity)
    nlinarith
  have h2 : w.len / (Real.pi * v) ≤ T := by
    rw [div_le_iff₀ (by positivity)]
    have : w.len / Real.pi * Real.pi = w.len := by field_simp
    nlinarith
  linarith

/-! ## The cyclic strategy of `k` robots in `model_circle` -/

/-- The slowest speed of the first `k` robots. -/
def vmin (k : ℕ) (spd : ℕ → ℝ) : ℝ := ⨅ i : Fin k, spd i

/-- `vmin k spd` is at most the speed `spd i` of each of the first `k` robots. -/
lemma vmin_le {k : ℕ} (spd : ℕ → ℝ) (i : Fin k) : vmin k spd ≤ spd i :=
  ciInf_le (Set.finite_range _).bddBelow i

/-- If `k > 0` and all speeds are positive, the slowest speed `vmin k spd` is positive (the infimum over the finite nonempty set is attained). -/
lemma vmin_pos {k : ℕ} (hk : 0 < k) {spd : ℕ → ℝ} (h : ∀ i, 0 < spd i) : 0 < vmin k spd := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  obtain ⟨i, hi⟩ := exists_eq_ciInf_of_finite (f := fun i : Fin k => spd i)
  unfold vmin
  rw [← hi]
  exact h i

/-- If `k > 0` and the first `k` robots all have the speed `spd 0`, then `vmin k spd = spd 0`. -/
lemma vmin_eq_of_equal {k : ℕ} (hk : 0 < k) {spd : ℕ → ℝ} (h : ∀ i < k, spd i = spd 0) :
    vmin k spd = spd 0 := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  apply le_antisymm
  · simpa using vmin_le spd (⟨0, hk⟩ : Fin k)
  · exact le_ciInf fun i => (h i i.2).ge

/-- Robot `i` of the cyclic strategy on the instance `w`: on a circle of positive length, the
`k` robots are equally spaced from the instance's start and all move counterclockwise at the
slowest speed of the team; on the circle of length `0` they stay at its one point. -/
def cycPos (k : ℕ) (w : SearchInstance) (i : Fin k) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  if 0 < w.len then cyclicK w.len (vmin k w.speeds) (circleAngle w.len w.start) k i t
  else w.start

/-- The idle time the cyclic strategy of `k` robots claims: `L / (k v_min)`. -/
def cycBound (k : ℕ) (L : ℝ) (_k' : ℕ) (spd : ℕ → ℝ) : ℝ :=
  if 0 < L then L / (k * vmin k spd) else 0

/-- The cyclic strategy of `k` robots as a `SearchStrategy`: robot `i` follows `cycPos k w i`, no coins or senders are used, the claimed idle time on the fence is `cycBound k`, and a robot reports the hidden point when it stands on it. -/
def cyclicKStrategy (k : ℕ) : SearchStrategy where
  k := k
  speed := fun _ => 1
  senders := ∅
  coins := fun _ => 0
  γ w _ i t := cycPos k w i t
  T := 0
  fenceBound := cycBound k
  reports w i t := if cycPos k w i t = w.hidden then some w.hidden else none

/-- If the instance start lies on the circle `circlePlane w.len`, every position of every robot of the cyclic strategy lies on that circle: the positive-length case follows from `cyclicK_mem`, the length-`0` case from the start being on the circle. -/
lemma cycPos_mem {k : ℕ} {w : SearchInstance} (hs : w.start ∈ circlePlane w.len) (i : Fin k)
    (t : ℝ) : cycPos k w i t ∈ circlePlane w.len := by
  unfold cycPos
  split_ifs with hL
  · exact cyclicK_mem hL.le _ k i t
  · exact hs

/-- For `k > 0` and positive speeds, robot `i` of the cyclic strategy respects its own speed bound `w.speeds i`: it moves at `vmin k w.speeds ≤ w.speeds i` (or stays still when the circle has length `0`). -/
lemma cycPos_speed {k : ℕ} (hk : 0 < k) {w : SearchInstance} (hpos : ∀ i, 0 < w.speeds i)
    (i : Fin k) : SpeedBounded (w.speeds i) (cycPos k w i) := by
  intro s t hs hst
  unfold cycPos
  split_ifs with hL
  · have h := cyclicK_speed hL (vmin_pos hk hpos).le (circleAngle w.len w.start) k i s t hs hst
    have hle := vmin_le w.speeds i
    have : vmin k w.speeds * (t - s) ≤ w.speeds i * (t - s) :=
      mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr hst)
    linarith
  · rw [dist_self]
    exact mul_nonneg (hpos i).le (sub_nonneg.mpr hst)

/-- For `k ≥ 1`, `cyclicKStrategy k` is admissible for `parts_circle`: it has `k` robots, starts on the fence, respects the speeds, stays on the fence, its communication condition holds trivially (it depends only on length, start and speeds, which agree across instances of the same shape), and its reports are exactly the hidden point when found. -/
theorem cyclicK_patrolAdmissible {k : ℕ} (hk : 1 ≤ k) :
    Compose.Admissible parts_circle (cyclicKStrategy k) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hk
  · intro w hw _ i
    have hdom := circle_domain (P := parts_circle) rfl hw
    rw [hdom.2.1, hdom.1]
    exact cycPos_mem hdom.2.2 i 0
  · intro w hw
    have hpos := speeds_pos (P := parts_circle) rfl hw
    exact ⟨fun i => hpos i.val, fun i => cycPos_speed hk hpos i⟩
  · intro w hw _ i t _
    have hdom := circle_domain (P := parts_circle) rfl hw
    rw [hdom.1]
    exact cycPos_mem hdom.2.2 i t
  · intro w w' _ _
    unfold Compose.CommOk
    intro hshape r i s hne
    exfalso
    apply hne
    rcases hshape with ⟨_, _, _, _, hstart, _, _, _, _, hlen, _, _, _, _, hspeeds_eq⟩
    simp only [cyclicKStrategy, cycPos]
    rw [hlen, hstart, hspeeds_eq]
  · intro w _
    intro i
    refine ⟨fun t ht => ?_, fun t y hy => ?_⟩
    · change cycPos k w i t = w.hidden at ht
      simp only [cyclicKStrategy, ht, ↓reduceIte]
    · simp only [cyclicKStrategy] at hy
      split_ifs at hy with hcond
      exact (Option.some_injective _ hy).symm
  · intro _ w _ _ _ _
    rfl
  · intro heq
    cases heq

/-- The cyclic strategy of `k ≥ 1` robots packaged as an algorithm of `model_circle`, with admissibility `cyclicK_patrolAdmissible`. -/
def cyclicKAlg (k : ℕ) (hk : 1 ≤ k) : model_circle.Algo :=
  ⟨cyclicKStrategy k, cyclicK_patrolAdmissible hk⟩

/-- **The cyclic strategy patrols every circle**: every robot moves one way, and the idle time is
`L / (k v_min)`. -/
theorem cyclicK_solves {k : ℕ} (hk : 1 ≤ k) (w : model_circle.World) :
    model_circle.Solves (cyclicKAlg k hk) w := by
  have hpos := speeds_pos (P := parts_circle) rfl w.2
  have hdom := circle_domain (P := parts_circle) rfl w.2
  have hL0 : 0 ≤ w.1.len := len_nonneg_of_mem_circlePlane hdom.2.2
  have hfence : w.1.fence = circlePlane w.1.len := by rw [hdom.2.1, hdom.1]
  have hk0 : 0 < k := hk
  have hboth :
      (∀ (r : Fin k → ℝ) (i : Fin k), OneWayMovement w.1.len (cycPos k w.1 i)) ∧
        Idle (fun i : Fin k => cycPos k w.1 i) w.1.fence (cycBound k w.1.len w.1.k w.1.speeds) := by
    rw [hfence]
    rcases hL0.lt_or_eq with hL | hL
    · have hv := vmin_pos hk0 hpos
      refine ⟨fun _ i => ?_, ?_⟩
      · have h := cyclicK_oneWay hL hv.le (circleAngle w.1.len w.1.start) k i
        unfold cycPos
        simpa [hL] using h
      · have h := cyclicK_idle hL hv hk0 (circleAngle w.1.len w.1.start)
        have hb : cycBound k w.1.len w.1.k w.1.speeds = w.1.len / (k * vmin k w.1.speeds) := by
          simp [cycBound, hL]
        rw [hb]
        intro y hy s hs
        obtain ⟨i, t, ht, hy'⟩ := h y hy s hs
        refine ⟨i, t, ht, ?_⟩
        simpa [cycPos, hL] using hy'
    · have hs0 : w.1.start = 0 := by
        have := hdom.2.2
        rw [← hL] at this
        exact eq_zero_of_mem_circlePlane_zero this
      have hnot : ¬ (0 < w.1.len) := by rw [← hL]; exact lt_irrefl 0
      refine ⟨fun _ i => ⟨fun _ => 0, fun _ _ _ _ _ => le_rfl, fun t _ => ?_⟩, ?_⟩
      · simp only [cycPos, hnot, ↓reduceIte, hs0]
        rw [← hL, fencePoint_zero]
      · have hb : cycBound k w.1.len w.1.k w.1.speeds = 0 := by simp [cycBound, hnot]
        rw [hb]
        intro y hy s _
        have hy0 : y = 0 := by
          rw [← hL] at hy
          exact eq_zero_of_mem_circlePlane_zero hy
        refine ⟨⟨0, hk0⟩, s, ⟨le_rfl, by linarith⟩, ?_⟩
        simp only [cycPos, hnot, ↓reduceIte, hs0, hy0]
  exact hboth

/-- A unit circle with `k` robots of speed `1`. -/
def unitWorldK (k : ℕ) : SearchInstance :=
  { unitWorld with k := k }

/-- For `k ≥ 1`, the unit circle with `k` robots of speed `1` (`unitWorldK k`) is a well-formed instance of `parts_circle`: one exit, fence the unit circle with the start on it, `k` robots, and the speeds and weight conditions hold. -/
theorem unitWorldK_wellFormed {k : ℕ} (hk : 1 ≤ k) :
    Compose.WellFormed parts_circle (unitWorldK k) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hk
  · show Problems.OneExit (unitWorldK k).exits
    simp [unitWorldK, unitWorld, Problems.OneExit]
  · exact ⟨rfl, rfl, fencePoint_mem_circlePlane (by norm_num) 0⟩
  · exact hk
  · exact hk
  · simp [unitWorldK, unitWorld, parts_circle]
  · exact Model.Speeds.Distinct.admitsUnit _ trivial
  · exact (Family.Patrolling.Goal.weightOk_iff _).2 trivial

/-- **Row `obligation_Czyzowicz2011Patrolling_circle_0`**, exactly as generated (G-P2):
[Czyzowicz2011Patrolling, Theorem 2] on the instances whose robots have one speed: for every
team `k ≥ 1`, the cyclic strategy of `k` robots patrols every circle it admits, and on those
with equal speeds its idle time is at most `L / Σ_{i<k} v_i`. -/
theorem obligation_Czyzowicz2011Patrolling_circle_0 :
    Claims.patrolling.obligation_Czyzowicz2011Patrolling_circle_0 model_circle
      model_circle_assumptions := by
  intro k hk
  refine ⟨cyclicKAlg k hk, fun _ => rfl, trivial, trivial, ?_, ?_⟩
  · refine ⟨⟨unitWorldK k, unitWorldK_wellFormed hk⟩, rfl, ?_⟩
    intro i _
    rfl
  · intro w hadm hD
    refine ⟨cyclicK_solves hk w, ?_⟩
    have hwk : w.1.k = k := hadm
    have hcost : model_circle.cost (cyclicKAlg k hk) w = cycBound k w.1.len w.1.k w.1.speeds :=
      SearchDistribution.expect_const _ _
    rw [hcost]
    change cycBound k w.1.len w.1.k w.1.speeds ≤
      w.1.len / ∑ i ∈ Finset.range w.1.k, w.1.speeds i
    have hD' : ∀ i < w.1.k, w.1.speeds i = w.1.speeds 0 := hD
    rw [hwk] at hD' ⊢
    have hk0 : 0 < k := hk
    have hsum : ∑ i ∈ Finset.range k, w.1.speeds i = k * w.1.speeds 0 := by
      rw [Finset.sum_congr rfl fun i hi => hD' i (Finset.mem_range.mp hi)]
      simp [Finset.sum_const, Finset.card_range]
    rw [hsum]
    unfold cycBound
    split_ifs with hL
    · rw [vmin_eq_of_equal hk0 hD']
    · have hdom := circle_domain (P := parts_circle) rfl w.2
      have hL0 : w.1.len = 0 :=
        le_antisymm (not_lt.mp hL) (len_nonneg_of_mem_circlePlane hdom.2.2)
      rw [hL0, zero_div]

end MobilityMatters.Survey.Patrolling.CircleCyclic
