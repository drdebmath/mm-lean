module

public import MobilityMatters.Assemble.Search.ComposeFacts
public import MobilityMatters.Survey.LinearSearch.SmartCow
public import MobilityMatters.Survey.LinearSearch.Rays
public import MobilityMatters.Survey.LinearSearch.Models.RaysRandomized
public import MobilityMatters.Formalization.Claims.LinearSearch.RaysRandomized

@[expose] public section

/-!
# The randomised strategy of [Kao1996Randomized] on `m` rays, on a finite grid (11 Nov 2026)

`obligation_Kao1996Randomized_rays_randomized_0`, read (reviewed `infimum`, `per_value`) as: for
every number `m ≥ 2` of rays and every `ε > 0`, one randomised strategy has expected ratio at
most `inf_{g>1} F(g) + ε`, `F(g) = 1 + (2/m)(g^m − 1)/((g − 1) ln g)`.

**The strategy** (`g = e^c`, `q = e^{c/N}`).  The robot draws an offset `o < m` and a phase
`p < N` uniformly (`mN` outcomes) and walks the zig-zag with turning points `q^p g^i`, trip `i`
on the ray `(i + o) mod m`.

**The expected time** for a target on ray `ρ` at distance `D ≥ 1`.  For the phase `p` let
`i₀` be the trip of `SmartCow` (`q^{p + N i₀} ≥ q^M ≥ D`, `M = ⌈N ln D / c⌉`), and let the
robot use the first trip `i₀ + u` on the ray `ρ` (`u < m`).  Its time is at most
`D + 2 q^{p+Ni₀} g^u/(g − 1)`.  Over the offsets, `u` runs over `0, …, m − 1` once each (the
map `o ↦ u` is an involution of `{0, …, m−1}`), and over the phases the turning points sum to
`q^M (g − 1)/(q − 1) ≤ q D (g − 1)/(q − 1)`.  So the expected ratio is at most
`1 + (2/m)(g^m − 1)/(g − 1)·(1/N + 1/c) = F(g) + (2/m)(g^m − 1)/((g − 1)N)`.
Take `g` within `ε/2` of the infimum and `N` large.
-/

namespace MobilityMatters.Survey.LinearSearch.SmartCowRays

open MobilityMatters.Search
open MobilityMatters.Assemble.Search
open MobilityMatters.Assemble.Search.Compose
open MobilityMatters.Assemble.Search.Assumptions
open MobilityMatters.Formalization
open MobilityMatters.Specs
open MobilityMatters.Survey.LinearSearch.SmartCow
open MobilityMatters.Survey.LinearSearch.Rays (rayPoint_zero dist_rayPoint_same dist_rayPoint_zero
  sameShape_rays)
open Finset

/-! ## 1. The grid of phases, for parameters `c > 0` and `N > 0` -/

section grid

variable (c : ℝ) (N : ℕ)

/-- The per-phase growth factor: `qp c N = Real.exp (c / N)`, the `N`-th root of `gp c`.
For `c > 0` and `N > 0` it exceeds `1` (see `qp_gt`); `qp c N ^ N = gp c` (see `qp_pow_N`). -/
noncomputable def qp : ℝ := Real.exp (c / N)
/-- The per-trip growth factor: `gp c = Real.exp c`, so `gp c > 1` when `c > 0` (see `gp_gt`).
It is `qp c N ^ N` when `0 < N` (see `qp_pow_N`). -/
noncomputable def gp : ℝ := Real.exp c
/-- The first grid index whose turning point reaches `D`: `MMp c N D = ⌈Real.log D * N / c⌉₊`.
For `1 ≤ D`, `qp c N ^ MMp c N D` lies between `D` and `qp c N * D` (see `qp_MM_ge` and `qp_MM_le`). -/
noncomputable def MMp (D : ℝ) : ℕ := ⌈Real.log D * N / c⌉₊
/-- The trip index for phase `p` at distance `D`: if the remainder `MMp c N D % N` is at most `p`,
then `MMp c N D / N`; otherwise `MMp c N D / N + 1`. Thus `p + N * idxp c N D p ≥ MMp c N D`.
-/
noncomputable def idxp (D : ℝ) (p : ℕ) : ℕ :=
  if MMp c N D % N ≤ p then MMp c N D / N else MMp c N D / N + 1

variable {c N} (hc : 0 < c) (hN : 0 < N)
include hc hN

omit hc in
/-- From `hN : 0 < N` (the hypothesis `hc : 0 < c` is not used), the natural number `N`
cast to `ℝ` is positive. -/
theorem Npos : (0 : ℝ) < N := by exact_mod_cast hN

omit hN in
/-- From `hc : 0 < c` (the hypothesis `hN : 0 < N` is not used), `gp c = Real.exp c` exceeds `1`. -/
theorem gp_gt : 1 < gp c := Real.one_lt_exp_iff.mpr hc

/-- From `hc : 0 < c` and `hN : 0 < N`, `qp c N = Real.exp (c / N)` exceeds `1`, since `c / N > 0`. -/
theorem qp_gt : 1 < qp c N := Real.one_lt_exp_iff.mpr (div_pos hc (Npos hN))

omit hc hN in
/-- For every `n : ℕ`, `qp c N ^ n = Real.exp (c * n / N)` (no hypothesis on `c` or `N` is needed). -/
theorem qp_pow (n : ℕ) : qp c N ^ n = Real.exp (c * n / N) := by
  rw [qp, ← Real.exp_nat_mul]; ring_nf

/-- From `hc : 0 < c` and `hN : 0 < N`, `qp c N ^ N = gp c`: the `N` phases compose to one trip. -/
theorem qp_pow_N : qp c N ^ N = gp c := by
  rw [qp_pow, gp]; congr 1; field_simp [(Npos hN).ne']

omit hc hN in
/-- For all `c` and `N`, `c / N ≤ qp c N - 1`, from `Real.add_one_le_exp (c / N)` (no hypothesis needed). -/
theorem qp_sub : c / N ≤ qp c N - 1 := by
  have := Real.add_one_le_exp (c / N); unfold qp; linarith

/-- From `hc : 0 < c`, `hN : 0 < N` and `hD : 1 ≤ D`, the turning point at index `MMp c N D`
is at least `D`. -/
theorem qp_MM_ge {D : ℝ} (hD : 1 ≤ D) : D ≤ qp c N ^ MMp c N D := by
  rw [qp_pow]
  have hl := Nat.le_ceil (Real.log D * N / c)
  have : Real.log D ≤ c * (MMp c N D : ℝ) / N := by
    rw [le_div_iff₀ (Npos hN)]
    have := mul_le_mul_of_nonneg_left hl hc.le
    unfold MMp
    calc Real.log D * N = c * (Real.log D * N / c) := by field_simp [hc.ne']
      _ ≤ _ := this
  calc D = Real.exp (Real.log D) := (Real.exp_log (by linarith)).symm
    _ ≤ _ := Real.exp_le_exp.mpr this

/-- From `hc : 0 < c`, `hN : 0 < N` and `hD : 1 ≤ D`, the turning point at index `MMp c N D`
is at most one phase factor `qp c N` beyond `D`. -/
theorem qp_MM_le {D : ℝ} (hD : 1 ≤ D) : qp c N ^ MMp c N D ≤ qp c N * D := by
  rw [qp_pow]
  have hNp := Npos hN
  have h0 : 0 ≤ Real.log D * N / c :=
    div_nonneg (mul_nonneg (Real.log_nonneg hD) hNp.le) hc.le
  have hl := Nat.ceil_lt_add_one h0
  have : c * (MMp c N D : ℝ) / N ≤ c / N + Real.log D := by
    rw [div_add' _ _ _ hNp.ne', div_le_div_iff_of_pos_right hNp]
    have := mul_le_mul_of_nonneg_left hl.le hc.le
    unfold MMp
    calc c * (⌈Real.log D * N / c⌉₊ : ℝ) ≤ c * (Real.log D * N / c + 1) := this
      _ = c + Real.log D * N := by field_simp [hc.ne']; ring
  calc Real.exp (c * (MMp c N D : ℝ) / N) ≤ Real.exp (c / N + Real.log D) :=
        Real.exp_le_exp.mpr this
    _ = qp c N * D := by rw [Real.exp_add, Real.exp_log (by linarith)]; rfl

omit hc in
/-- From `hN : 0 < N` (the hypothesis `hc : 0 < c` is not used), for every `D : ℝ` and `p : ℕ`, the first grid index `MMp c N D` is at most `p + N * idxp c N D p`: the trip index chosen for phase `p` reaches the first turning point at least `D`. -/
theorem expo_ge (D : ℝ) (p : ℕ) : MMp c N D ≤ p + N * idxp c N D p := by
  have h := Nat.div_add_mod (MMp c N D) N
  have hm := Nat.mod_lt (MMp c N D) hN
  unfold idxp; split_ifs with hp
  · nlinarith
  · rw [Nat.mul_succ]; omega

/-- From `hc : 0 < c` and `hN : 0 < N`, the turning points over all phases `p ∈ range N` sum to `qp c N ^ MMp c N D * (gp c - 1) / (qp c N - 1)`: as `p` runs through one block of `N` phases, `idxp c N D p` takes the two consecutive trip indices, giving a geometric sum. -/
theorem sum_turn (D : ℝ) :
    ∑ p ∈ range N, qp c N ^ (p + N * idxp c N D p) =
      qp c N ^ MMp c N D * (gp c - 1) / (qp c N - 1) := by
  set m := MMp c N D % N with hmdef
  set a := MMp c N D / N with hadef
  have hm : m < N := Nat.mod_lt _ hN
  have hq := qp_gt hc hN
  have hq1 : qp c N - 1 ≠ 0 := by linarith
  have hsplit := Finset.sum_range_add_sum_Ico (fun p => qp c N ^ (p + N * idxp c N D p)) hm.le
  rw [← hsplit]
  have h1 : ∑ p ∈ range m, qp c N ^ (p + N * idxp c N D p) = qp c N ^ (N * a) * qp c N ^ N *
      ((qp c N ^ m - 1) / (qp c N - 1)) := by
    rw [← geom_sum_eq (by linarith : qp c N ≠ 1), Finset.mul_sum]
    refine Finset.sum_congr rfl (fun p hp => ?_)
    have hp' : p < m := Finset.mem_range.mp hp
    have : idxp c N D p = a + 1 := by unfold idxp; split_ifs <;> omega
    rw [this, ← pow_add, ← pow_add]; congr 1; ring
  have h2 : ∑ p ∈ Ico m N, qp c N ^ (p + N * idxp c N D p) = qp c N ^ (N * a) *
      ((qp c N ^ N - qp c N ^ m) / (qp c N - 1)) := by
    rw [← geom_sum_Ico (by linarith : qp c N ≠ 1) hm.le, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun p hp => ?_)
    have hp' : m ≤ p := (Finset.mem_Ico.mp hp).1
    have : idxp c N D p = a := by unfold idxp; split_ifs <;> omega
    rw [this, ← pow_add]; congr 1; ring
  rw [h1, h2]
  have hM : qp c N ^ MMp c N D = qp c N ^ (N * a) * qp c N ^ m := by
    rw [← pow_add, Nat.div_add_mod]
  rw [hM, ← qp_pow_N hc hN]
  field_simp
  ring

end grid

/-! ## 2. The zig-zag on `m` rays -/

section rays

variable {A r : ℝ}

/-- The distance from the junction at the time `t`. -/
noncomputable def rad (A r t : ℝ) : ℝ :=
  turn A r (SmartCow.tripIdx A r t) - |t - (tstart A r (SmartCow.tripIdx A r t) + turn A r (SmartCow.tripIdx A r t))|

/-- From `hA : 0 < A` and `hr : 1 < r`, if `t` lies in the trip interval `tstart A r i ≤ t ≤ tstart A r (i + 1)`, then the distance from the junction is `turn A r i - |t - (tstart A r i + turn A r i)|`: the robot goes out to `turn A r i` and back during trip `i`. -/
theorem rad_on (hA : 0 < A) (hr : 1 < r) {t : ℝ} {i : ℕ} (h1 : tstart A r i ≤ t)
    (h2 : t ≤ tstart A r (i + 1)) :
    rad A r t = turn A r i - |t - (tstart A r i + turn A r i)| := by
  have ht : 0 ≤ t := by
    have := tstart_mono hA hr (Nat.zero_le i); rw [tstart_zero] at this; linarith
  rcases h2.lt_or_eq with h2 | h2
  · unfold rad; rw [SmartCow.tripIdx_eq hA hr ht h1 h2]
  · have hidx : SmartCow.tripIdx A r t = i + 1 := by
      apply SmartCow.tripIdx_eq hA hr ht (le_of_eq h2.symm)
      rw [h2, tstart_succ (i := i + 1)]; linarith [turn_pos hA hr (i + 1)]
    unfold rad
    rw [hidx, h2, tstart_succ]
    have e1 : |tstart A r i + 2 * turn A r i - (tstart A r i + 2 * turn A r i + turn A r (i + 1))|
        = turn A r (i + 1) := by
      rw [show tstart A r i + 2 * turn A r i - (tstart A r i + 2 * turn A r i + turn A r (i + 1))
        = -turn A r (i + 1) by ring, abs_neg, abs_of_pos (turn_pos hA hr _)]
    have e2 : |tstart A r i + 2 * turn A r i - (tstart A r i + turn A r i)| = turn A r i := by
      rw [show tstart A r i + 2 * turn A r i - (tstart A r i + turn A r i) = turn A r i by ring,
        abs_of_pos (turn_pos hA hr _)]
    rw [e1, e2]; ring

/-- From `hA : 0 < A`, `hr : 1 < r` and `ht : 0 ≤ t`, the distance `rad A r t` from the junction is nonnegative, at most the time elapsed since the start of the current trip `t - tstart A r (SmartCow.tripIdx A r t)`, and at most the time remaining until the next trip starts, `tstart A r (SmartCow.tripIdx A r t + 1) - t`. -/
theorem rad_bounds (hA : 0 < A) (hr : 1 < r) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ rad A r t ∧ rad A r t ≤ t - tstart A r (SmartCow.tripIdx A r t) ∧
      rad A r t ≤ tstart A r (SmartCow.tripIdx A r t + 1) - t := by
  obtain ⟨h1, h2⟩ := SmartCow.tripIdx_spec hA hr ht
  rw [rad_on hA hr h1 h2.le]
  rw [tstart_succ] at h2 ⊢
  refine ⟨?_, ?_, ?_⟩
  · have : |t - (tstart A r (SmartCow.tripIdx A r t) + turn A r (SmartCow.tripIdx A r t))| ≤
        turn A r (SmartCow.tripIdx A r t) := by rw [abs_le]; constructor <;> linarith
    linarith
  · linarith [neg_abs_le (t - (tstart A r (SmartCow.tripIdx A r t) + turn A r (SmartCow.tripIdx A r t)))]
  · linarith [le_abs_self (t - (tstart A r (SmartCow.tripIdx A r t) + turn A r (SmartCow.tripIdx A r t)))]

/-- The position on the star of `m` rays, trip `i` on the ray `(i + o) mod m`. -/
noncomputable def rpos (m o : ℕ) (A r t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  rayPoint m ((SmartCow.tripIdx A r t + o) % m) (rad A r t)

/-- From `hA : 0 < A` and `hr : 1 < r`, for every offset `o : ℕ` and number `m : ℕ` of rays, the position at time `0` is the junction `0`: the robot starts at the junction on trip `0` before moving out. -/
theorem rpos_zero (hA : 0 < A) (hr : 1 < r) (m o : ℕ) : rpos m o A r 0 = 0 := by
  unfold rpos
  rw [rad_on hA hr (i := 0) (by rw [tstart_zero]) (by
    rw [tstart_succ, tstart_zero]; linarith [turn_pos hA hr 0]), tstart_zero]
  rw [zero_sub, zero_add, abs_neg, abs_of_pos (turn_pos hA hr 0), sub_self, rayPoint_zero]

/-- From `hA : 0 < A`, `hr : 1 < r` and `ht : 0 ≤ t`, the position `rpos m o A r t` lies in `starPlane m`: it is on the ray `(SmartCow.tripIdx A r t + o) % m` at the nonnegative distance `rad A r t` from the junction. -/
theorem rpos_mem (hA : 0 < A) (hr : 1 < r) (m o : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    rpos m o A r t ∈ starPlane m :=
  ⟨_, rad A r t, rfl, (rad_bounds hA hr ht).1⟩

/-- From `hA : 0 < A`, `hr : 1 < r`, `hs : 0 ≤ s` and `hst : s ≤ t`, the robot moves at speed at most `1` between times `s` and `t`: `dist (rpos m o A r s) (rpos m o A r t) ≤ t - s`. -/
theorem rpos_speed (hA : 0 < A) (hr : 1 < r) (m o : ℕ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    dist (rpos m o A r s) (rpos m o A r t) ≤ t - s := by
  have ht : 0 ≤ t := hs.trans hst
  obtain ⟨hs1, hs2⟩ := SmartCow.tripIdx_spec hA hr hs
  obtain ⟨ht1, ht2⟩ := SmartCow.tripIdx_spec hA hr ht
  rcases Nat.lt_trichotomy (SmartCow.tripIdx A r s) (SmartCow.tripIdx A r t) with hlt | heq | hgt
  · obtain ⟨hn1, -, hr1⟩ := rad_bounds hA hr hs
    obtain ⟨hn2, hr2, -⟩ := rad_bounds hA hr ht
    have hle := tstart_mono hA hr (show SmartCow.tripIdx A r s + 1 ≤ SmartCow.tripIdx A r t by omega)
    unfold rpos
    calc _ ≤ dist (rayPoint m ((SmartCow.tripIdx A r s + o) % m) (rad A r s)) 0 +
          dist 0 (rayPoint m ((SmartCow.tripIdx A r t + o) % m) (rad A r t)) := dist_triangle _ 0 _
      _ = rad A r s + rad A r t := by
          rw [dist_rayPoint_zero, dist_comm, dist_rayPoint_zero, abs_of_nonneg hn1,
            abs_of_nonneg hn2]
      _ ≤ t - s := by linarith
  · unfold rpos
    rw [heq, dist_rayPoint_same, rad_on hA hr hs1 hs2.le, rad_on hA hr ht1 ht2.le, heq]
    set cc := tstart A r (SmartCow.tripIdx A r t) + turn A r (SmartCow.tripIdx A r t)
    have key := abs_abs_sub_abs_le (t - cc) (s - cc)
    rw [show t - cc - (s - cc) = t - s by ring, abs_of_nonneg (sub_nonneg.mpr hst)] at key
    rw [show turn A r (SmartCow.tripIdx A r t) - |s - cc| - (turn A r (SmartCow.tripIdx A r t) - |t - cc|) =
      |t - cc| - |s - cc| by ring]
    exact key
  · have := tstart_mono hA hr (show SmartCow.tripIdx A r t + 1 ≤ SmartCow.tripIdx A r s by omega); linarith

/-- **At the time `tstart i + D` the robot is on the ray of trip `i` at distance `D`.** -/
theorem rpos_reach (hA : 0 < A) (hr : 1 < r) (m o : ℕ) {i : ℕ} {D : ℝ} (hD0 : 0 ≤ D)
    (hD : D ≤ turn A r i) :
    rpos m o A r (tstart A r i + D) = rayPoint m ((i + o) % m) D := by
  have hpos := turn_pos hA hr i
  have ht0 : 0 ≤ tstart A r i + D := by
    have := tstart_mono hA hr (Nat.zero_le i); rw [tstart_zero] at this; linarith
  have hidx : SmartCow.tripIdx A r (tstart A r i + D) = i :=
    SmartCow.tripIdx_eq hA hr ht0 (by linarith) (by rw [tstart_succ]; linarith)
  unfold rpos
  rw [hidx, rad_on hA hr (by linarith) (by rw [tstart_succ]; linarith)]
  congr 1
  rw [show tstart A r i + D - (tstart A r i + turn A r i) = -(turn A r i - D) by ring, abs_neg,
    abs_of_nonneg (by linarith)]
  ring

end rays

/-! ## 3. The offsets: the wait `u` runs over `0, …, m − 1` -/

/-- The wait of the offset `o`: the first trip `i₀ + u` with `(i₀ + u + o) mod m = ρ`. -/
def wait (m ρ i₀ o : ℕ) : ℕ := (ρ + m - (i₀ + o) % m) % m

/-- From `hm : 0 < m`, the wait `wait m ρ i₀ o` is less than `m`, since it is defined by taking a residue modulo `m`. -/
theorem wait_lt {m : ℕ} (hm : 0 < m) (ρ i₀ o : ℕ) : wait m ρ i₀ o < m := Nat.mod_lt _ hm

/-- From `hm : 0 < m` and `hρ : ρ < m`, the wait brings the trip `i₀ + wait m ρ i₀ o` onto the target ray `ρ`: `(i₀ + wait m ρ i₀ o + o) % m = ρ`, where `o` is the offset of the current trip. -/
theorem wait_hit {m ρ : ℕ} (hm : 0 < m) (hρ : ρ < m) (i₀ o : ℕ) :
    (i₀ + wait m ρ i₀ o + o) % m = ρ := by
  unfold wait
  set a := (i₀ + o) % m with ha
  have ham : a < m := Nat.mod_lt _ hm
  rw [show i₀ + (ρ + m - a) % m + o = (i₀ + o) + (ρ + m - a) % m by ring, Nat.add_mod,
    ← ha, Nat.mod_mod, Nat.add_mod_mod, show a + (ρ + m - a) = ρ + m by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt hρ]

/-- If `x < m` and `z < m` and both `(i₀ + y + x) % m` and `(i₀ + y + z) % m` equal `ρ`, then `x = z`: a residue modulo `m` has a unique representative in `range m`. The hypothesis `_hm : 0 < m` is not used. -/
theorem wait_unique {m ρ : ℕ} (_hm : 0 < m) {i₀ y x z : ℕ} (hx : x < m) (hz : z < m)
    (h1 : (i₀ + y + x) % m = ρ) (h2 : (i₀ + y + z) % m = ρ) : x = z := by
  have : (i₀ + y) + x ≡ (i₀ + y) + z [MOD m] := by
    unfold Nat.ModEq; rw [h1, h2]
  have := Nat.ModEq.add_left_cancel' (i₀ + y) this
  unfold Nat.ModEq at this
  rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hz] at this

/-- From `hm : 0 < m`, `hρ : ρ < m` and `ho : o < m`, `wait m ρ i₀` is an involution on offsets in `range m`: waiting by the wait for the wait for `o` returns `o`. -/
theorem wait_invol {m ρ : ℕ} (hm : 0 < m) (hρ : ρ < m) (i₀ : ℕ) {o : ℕ} (ho : o < m) :
    wait m ρ i₀ (wait m ρ i₀ o) = o := by
  have h1 := wait_hit hm hρ i₀ (wait m ρ i₀ o)
  have h2 := wait_hit hm hρ i₀ o
  exact wait_unique hm (ρ := ρ) (i₀ := i₀) (y := wait m ρ i₀ o) (wait_lt hm _ _ _) ho
    (by rw [add_right_comm]; exact h1) h2

/-- From `hm : 0 < m` and `hρ : ρ < m`, reindexing a sum over offsets by the wait is a permutation of `range m`: `∑ o ∈ range m, f (wait m ρ i₀ o) = ∑ u ∈ range m, f u` for every `f : ℕ → ℝ`. -/
theorem sum_wait {m ρ : ℕ} (hm : 0 < m) (hρ : ρ < m) (i₀ : ℕ) (f : ℕ → ℝ) :
    ∑ o ∈ range m, f (wait m ρ i₀ o) = ∑ u ∈ range m, f u := by
  refine Finset.sum_nbij' (wait m ρ i₀) (wait m ρ i₀) (fun o _ => ?_) (fun u _ => ?_)
    (fun o ho => ?_) (fun u hu => ?_) (fun _ _ => rfl)
  · exact Finset.mem_range.mpr (wait_lt hm _ _ _)
  · exact Finset.mem_range.mpr (wait_lt hm _ _ _)
  · exact wait_invol hm hρ i₀ (Finset.mem_range.mp ho)
  · exact wait_invol hm hρ i₀ (Finset.mem_range.mp hu)

/-! ## 4. The expected time -/

theorem turn_le_of_le {A r : ℝ} (hA : 0 < A) (hr : 1 < r) {i j : ℕ} (h : i ≤ j) :
    turn A r i ≤ turn A r j := by
  unfold turn
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr.le h) hA.le

theorem sum_range_mul (m N : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ range (m * N), f j = ∑ o ∈ range m, ∑ p ∈ range N, f (o * N + p) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

section expected

variable (m : ℕ) (c : ℝ) (N : ℕ)

/-- The offset of the outcome `j`. -/
def off (j : ℕ) : ℕ := (j / N) % m
/-- The phase of the outcome `j`. -/
def phs (j : ℕ) : ℕ := j % N
/-- The first turning point of the outcome `j`. -/
noncomputable def ampR (j : ℕ) : ℝ := qp c N ^ phs N j

/-- The time of the outcome `j` for a target on ray `ρ` at distance `D`. -/
noncomputable def tR (ρ : ℕ) (D : ℝ) (j : ℕ) : ℝ :=
  tstart (ampR c N j) (gp c) (idxp c N D (phs N j) + wait m ρ (idxp c N D (phs N j)) (off m N j))
    + D

/-- The claimed ratio `1 + (2/m)(g^m − 1)/(g − 1)·(1/N + 1/c)`. -/
noncomputable def bnd : ℝ := 1 + 2 / m * ((gp c ^ m - 1) / (gp c - 1)) * (1 / N + 1 / c)

variable {m c N} (hm : 0 < m) (hc : 0 < c) (hN : 0 < N)
include hm hc hN

omit hm in
theorem ampR_pos (j : ℕ) : 0 < ampR c N j := pow_pos (by linarith [qp_gt hc hN]) _

omit hm in
theorem tR_nonneg {ρ : ℕ} {D : ℝ} (hD : 0 ≤ D) (j : ℕ) : 0 ≤ tR m c N ρ D j := by
  have := tstart_mono (ampR_pos hc hN j) (gp_gt hc)
    (Nat.zero_le (idxp c N D (phs N j) + wait m ρ (idxp c N D (phs N j)) (off m N j)))
  rw [tstart_zero] at this
  unfold tR; linarith

/-- **In every outcome the robot is at the target at its time.** -/
theorem rpos_tR {ρ : ℕ} (hρ : ρ < m) {D : ℝ} (hD : 1 ≤ D) (j : ℕ) :
    rpos m (off m N j) (ampR c N j) (gp c) (tR m c N ρ D j) = rayPoint m ρ D := by
  have hA := ampR_pos hc hN j
  set i₀ := idxp c N D (phs N j)
  set u := wait m ρ i₀ (off m N j)
  have hturn : D ≤ turn (ampR c N j) (gp c) (i₀ + u) := by
    refine le_trans ?_ (turn_le_of_le hA (gp_gt hc) (Nat.le_add_right i₀ u))
    unfold turn ampR
    rw [← qp_pow_N hc hN, ← pow_mul, ← pow_add]
    exact (qp_MM_ge hc hN hD).trans (pow_le_pow_right₀ (qp_gt hc hN).le (expo_ge hN D _))
  unfold tR
  rw [rpos_reach hA (gp_gt hc) m _ (by linarith) hturn, wait_hit hm hρ]

omit hm in
/-- The time of one outcome: `D + 2 q^{p + N i₀} g^u/(g − 1)`. -/
theorem tR_le {ρ : ℕ} {D : ℝ} (j : ℕ) :
    tR m c N ρ D j ≤ D + 2 * qp c N ^ (phs N j + N * idxp c N D (phs N j)) *
      gp c ^ wait m ρ (idxp c N D (phs N j)) (off m N j) / (gp c - 1) := by
  have h := tstart_le (ampR_pos hc hN j) (gp_gt hc)
    (idxp c N D (phs N j) + wait m ρ (idxp c N D (phs N j)) (off m N j))
  have e : turn (ampR c N j) (gp c)
      (idxp c N D (phs N j) + wait m ρ (idxp c N D (phs N j)) (off m N j)) =
      qp c N ^ (phs N j + N * idxp c N D (phs N j)) *
        gp c ^ wait m ρ (idxp c N D (phs N j)) (off m N j) := by
    unfold turn ampR
    rw [pow_add, ← qp_pow_N hc hN, ← pow_mul, pow_add]; ring
  rw [e] at h
  unfold tR
  have : 2 * (qp c N ^ (phs N j + N * idxp c N D (phs N j)) *
      gp c ^ wait m ρ (idxp c N D (phs N j)) (off m N j)) / (gp c - 1) =
      2 * qp c N ^ (phs N j + N * idxp c N D (phs N j)) *
      gp c ^ wait m ρ (idxp c N D (phs N j)) (off m N j) / (gp c - 1) := by ring
  linarith

/-- **The expected time is at most `bnd · D`.** -/
theorem expected_le {ρ : ℕ} (hρ : ρ < m) {D : ℝ} (hD : 1 ≤ D) :
    ∑ j ∈ range (m * N), 1 / ((m : ℝ) * N) * tR m c N ρ D j ≤ bnd m c N * D := by
  have hg := gp_gt hc
  have hq := qp_gt hc hN
  have hg1 : 0 < gp c - 1 := by linarith
  have hq1 : 0 < qp c N - 1 := by linarith
  have hNr := Npos hN
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  rw [← Finset.mul_sum, sum_range_mul]
  -- the bound of each outcome, in the coordinates `(o, p)`
  have hdec : ∀ o ∈ range m, ∀ p ∈ range N, off m N (o * N + p) = o ∧ phs N (o * N + p) = p := by
    intro o ho p hp
    have ho' := Finset.mem_range.mp ho
    have hp' := Finset.mem_range.mp hp
    refine ⟨?_, ?_⟩
    · unfold off; rw [show (o * N + p) / N = o by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt hp', zero_add],
        Nat.mod_eq_of_lt ho']
    · unfold phs; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp']
  set E : ℕ → ℝ := fun p => qp c N ^ (p + N * idxp c N D p)
  have hsum : ∑ o ∈ range m, ∑ p ∈ range N, tR m c N ρ D (o * N + p) ≤
      ∑ o ∈ range m, ∑ p ∈ range N,
        (D + 2 * E p * gp c ^ wait m ρ (idxp c N D p) o / (gp c - 1)) := by
    refine Finset.sum_le_sum (fun o ho => Finset.sum_le_sum (fun p hp => ?_))
    have := tR_le (m := m) hc hN (ρ := ρ) (D := D) (o * N + p)
    obtain ⟨h1, h2⟩ := hdec o ho p hp
    rw [h1, h2] at this
    exact this
  have hval : ∑ o ∈ range m, ∑ p ∈ range N,
        (D + 2 * E p * gp c ^ wait m ρ (idxp c N D p) o / (gp c - 1)) =
      m * N * D + 2 / (gp c - 1) * ((gp c ^ m - 1) / (gp c - 1)) * ∑ p ∈ range N, E p := by
    rw [Finset.sum_comm]
    have : ∀ p ∈ range N, ∑ o ∈ range m,
        (D + 2 * E p * gp c ^ wait m ρ (idxp c N D p) o / (gp c - 1)) =
        m * D + 2 / (gp c - 1) * ((gp c ^ m - 1) / (gp c - 1)) * E p := by
      intro p _
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hw := sum_wait hm hρ (idxp c N D p) (fun u => 2 * E p * gp c ^ u / (gp c - 1))
      rw [hw, ← Finset.sum_div, ← Finset.mul_sum, geom_sum_eq hg.ne']
      ring
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, ← Finset.mul_sum]
    ring
  have hE : ∑ p ∈ range N, E p ≤ qp c N * D * (gp c - 1) / (qp c N - 1) := by
    rw [sum_turn hc hN D]
    have := qp_MM_le hc hN hD
    gcongr
  have hqq : qp c N / (qp c N - 1) ≤ 1 + N / c := by
    have h := qp_sub (c := c) (N := N)
    rw [div_le_iff₀ hq1]
    have : 1 ≤ N / c * (qp c N - 1) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]
      rw [div_le_iff₀ hNr] at h; linarith
    nlinarith
  have hgm : 0 ≤ (gp c ^ m - 1) / (gp c - 1) :=
    div_nonneg (by linarith [one_le_pow₀ (M₀ := ℝ) hg.le (n := m)]) hg1.le
  have hD0 : 0 ≤ D := by linarith
  calc 1 / ((m : ℝ) * N) * ∑ o ∈ range m, ∑ p ∈ range N, tR m c N ρ D (o * N + p)
      ≤ 1 / ((m : ℝ) * N) * (m * N * D + 2 / (gp c - 1) * ((gp c ^ m - 1) / (gp c - 1)) *
          ∑ p ∈ range N, E p) := by
        rw [← hval]; gcongr
    _ ≤ 1 / ((m : ℝ) * N) * (m * N * D + 2 / (gp c - 1) * ((gp c ^ m - 1) / (gp c - 1)) *
          (qp c N * D * (gp c - 1) / (qp c N - 1))) := by gcongr
    _ = D + 2 / m * ((gp c ^ m - 1) / (gp c - 1)) * D / N * (qp c N / (qp c N - 1)) := by
        field_simp
    _ ≤ D + 2 / m * ((gp c ^ m - 1) / (gp c - 1)) * D / N * (1 + N / c) := by gcongr
    _ = bnd m c N * D := by unfold bnd; field_simp

end expected

/-! ## 5. The strategy -/

/-- The `mN` equally likely outcomes `j`, written as the real `j`. -/
noncomputable def rDist (m N : ℕ) (hmN : 0 < m * N) : SearchDistribution 1 where
  support := (List.range (m * N)).map
    (fun j : ℕ => (((fun _ => (j : ℝ)) : Fin 1 → ℝ), (1 / ((m : ℝ) * N) : ℝ)))
  prob_nonneg := by
    intro p hp
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hp
    positivity
  prob_sum := by
    rw [List.map_map, list_sum_range]
    simp only [Function.comp_apply, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have : (0 : ℝ) < m * N := by exact_mod_cast hmN
    push_cast
    exact mul_one_div_cancel this.ne'

/-- The trajectory of the outcome `ρ'` on the star of the instance. -/
noncomputable def rPlan (m : ℕ) (c : ℝ) (N : ℕ) (rays : ℕ) (ρ' : Fin 1 → ℝ) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  rpos rays (off m N (outcome ρ')) (ampR c N (outcome ρ')) (gp c) t

/-- **The strategy for `m` rays**, with the parameters `c` and `N`. -/
noncomputable def rcow (m : ℕ) (c : ℝ) (N : ℕ) (hmN : 0 < m * N) : SearchStrategy where
  k := 1
  speed := fun _ => 1
  senders := ∅
  coins := fun _ => 0
  γ := fun w ρ' _ t => rPlan m c N w.rays ρ' t
  T := bnd m c N
  raysBound := fun _ => bnd m c N
  reports := fun w _ t =>
    if rPlan m c N w.rays (fun _ => 0) t = w.hidden then some w.hidden else none
  dist := rDist m N hmN

section strategy

variable {m : ℕ} {c : ℝ} {N : ℕ} (hm : 2 ≤ m) (hc : 0 < c) (hN : 0 < N)
include hm hc hN

omit hc in
theorem hmN : 0 < m * N := Nat.mul_pos (by omega) hN

theorem rcow_admissible :
    Admissible Models.parts_rays_randomized (rcow m c N (hmN hm hN)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show Problems.RobotsOne _
    simp [Problems.RobotsOne, rcow]
  · intro w hw _ i
    have hdom : Family.Domain.Rays.meaning.ok w := hw.2.2.1
    show rPlan m c N w.rays _ 0 = w.start
    rw [hdom.2.2.2.2.2.1]
    exact rpos_zero (ampR_pos hc hN _) (gp_gt hc) _ _
  · intro w hw i s t hs hst
    rw [one_mul]
    exact rpos_speed (ampR_pos hc hN _) (gp_gt hc) _ _ hs hst
  · intro w hw _ _ t ht
    have hdom : Family.Domain.Rays.meaning.ok w := hw.2.2.1
    rw [hdom.2.2.2.2.1]
    exact rpos_mem (ampR_pos hc hN _) (gp_gt hc) _ _ ht
  · intro w w' _ _ hshape _ _ s hne
    exfalso
    have hrays := sameShape_rays hshape
    exact hne (by simp [rcow, hrays])
  · intro w _ i
    exact reports_reliable (fun _ _ => rfl) i
  · intro h
    exact absurd h (by decide)
  · intro _ _
    rfl

/-- The strategy as an algorithm of the model. -/
noncomputable def rcowAlg : Models.model_rays_randomized.Algo :=
  ⟨rcow m c N (hmN hm hN), rcow_admissible hm hc hN⟩

theorem rcow_solves (w : Models.model_rays_randomized.World) (hw : w.1.rays = m) :
    Models.model_rays_randomized.Solves (rcowAlg hm hc hN) w := by
  have hwf : WellFormed Models.parts_rays_randomized w.1 := w.2
  have hdom : Family.Domain.Rays.meaning.ok w.1 := hwf.2.2.1
  obtain ⟨-, hr, hD, hhidden, -, hstart, -⟩ := hdom
  rw [hw] at hr hhidden
  show LinearSearchRandomWithin (rcow m c N (hmN hm hN)) w.1
  refine ⟨fun p _ i s t hs hst => ?_, fun p _ w' hsh i s hne => absurd (by
      show rPlan m c N w.1.rays p.1 s = rPlan m c N w'.rays p.1 s
      rw [sameShape_rays hsh]) hne, fun ρ' => tR m c N w.1.ray w.1.radius (outcome ρ'), ?_, ?_⟩
  · show dist (rPlan m c N w.1.rays p.1 s) (rPlan m c N w.1.rays p.1 t) ≤ 1 * (t - s)
    rw [one_mul]
    exact rpos_speed (ampR_pos hc hN _) (gp_gt hc) _ _ hs hst
  · intro p hp
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hp
    have ho : outcome (fun _ => (j : ℝ)) = j := Nat.floor_natCast j
    refine ⟨⟨0, show 0 < 1 by norm_num⟩, tR_nonneg hc hN (by linarith) _, ?_⟩
    dsimp only
    show rPlan m c N w.1.rays _ _ = w.1.hidden
    unfold rPlan
    rw [ho, hw, rpos_tR (by omega) hc hN hr hD, hhidden]
  · show (rDist m N (hmN hm hN)).expect (fun ρ' => tR m c N w.1.ray w.1.radius (outcome ρ')) ≤
      bnd m c N * dist w.1.start w.1.hidden
    rw [hstart, hhidden, dist_comm, dist_rayPoint_zero, abs_of_nonneg (by linarith)]
    unfold SearchDistribution.expect rDist
    simp only [List.map_map]
    rw [list_sum_range]
    refine le_of_eq_of_le (Finset.sum_congr rfl (fun j _ => ?_)) (expected_le (by omega) hc hN hr hD)
    simp [outcome]

theorem rcow_cost (w : Models.model_rays_randomized.World) :
    Models.model_rays_randomized.cost (rcowAlg hm hc hN) w = bnd m c N := by
  show (rDist m N (hmN hm hN)).expect (fun _ => bnd m c N) = _
  rw [SearchDistribution.expect_const]

end strategy

/-! ## 6. The row -/

/-- An admitted instance with `m` rays. -/
noncomputable def mInst (m : ℕ) : SearchInstance :=
  { instanceOf .rays .one 1 with
    rays := m
    ray := 0
    radius := 1
    hidden := rayPoint m 0 1
    exits := ({rayPoint m 0 1} : Finset (EuclideanSpace ℝ (Fin 2)))
    domain := starPlane m }

theorem mInst_wf {m : ℕ} (hm : 2 ≤ m) : WellFormed Models.parts_rays_randomized (mInst m) := by
  refine ⟨rfl, ?_, ⟨hm, (show 0 < m by omega), (show (1 : ℝ) ≤ 1 from le_rfl), rfl, rfl, rfl,
    Finset.mem_singleton_self _⟩, Nat.one_pos, Nat.one_pos, by simp [mInst, instanceOf], trivial,
    fun h => nomatch h⟩
  show ({rayPoint m 0 1} : Finset _).card = 1
  simp

/-- `bnd = F(g) + (2/m)(g^m − 1)/((g − 1) N)` with `F(g) = 1 + (2/m)(g^m − 1)/((g − 1) ln g)`. -/
theorem bnd_eq {m : ℕ} {c : ℝ} {N : ℕ} :
    bnd m c N = (1 + 2 / m * ((gp c ^ m - 1) / (gp c - 1) / c)) +
      2 / m * ((gp c ^ m - 1) / (gp c - 1)) / N := by
  unfold bnd; ring

/-- **[Kao1996Randomized], `rays-randomized`** — for every number `m ≥ 2` of rays and every
`ε > 0`, a randomised strategy with expected ratio at most the infimum `+ ε`, exactly as
generated. -/
theorem obligation_Kao1996Randomized_rays_randomized_0 :
    Claims.linear_search.obligation_Kao1996Randomized_rays_randomized_0
      Models.model_rays_randomized rfl := by
  intro μ ⟨m, hm, hmμ⟩ ε hε
  subst hmμ
  set F : Set.Ioi (1 : ℝ) → ℝ := fun g => 1 + 2 / (m : ℝ) *
    (((g : ℝ) ^ ((m : ℝ) : ℝ) - 1) / ((g : ℝ) - 1) / Real.log (g : ℝ)) with hF
  obtain ⟨⟨g₀, hg₀⟩, hlt⟩ : ∃ g, F g < (⨅ g, F g) + ε / 2 :=
    exists_lt_of_ciInf_lt (lt_add_of_pos_right _ (half_pos hε))
  have hg₀1 : 1 < g₀ := hg₀
  set c := Real.log g₀ with hcdef
  have hc : 0 < c := Real.log_pos hg₀1
  have hgc : gp c = g₀ := Real.exp_log (by linarith)
  set K := 2 / (m : ℝ) * ((g₀ ^ m - 1) / (g₀ - 1)) with hK
  have hK0 : 0 ≤ K := by
    have : 0 ≤ (g₀ ^ m - 1) / (g₀ - 1) :=
      div_nonneg (by linarith [one_le_pow₀ (M₀ := ℝ) hg₀1.le (n := m)]) (by linarith)
    positivity
  set N := ⌈2 * K / ε⌉₊ + 1 with hNdef
  have hN : 0 < N := Nat.succ_pos _
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hKN : K / N ≤ ε / 2 := by
    rw [div_le_iff₀ hNr]
    have h1 := Nat.le_ceil (2 * K / ε)
    have h2 : (⌈2 * K / ε⌉₊ : ℝ) + 1 = N := by rw [hNdef]; push_cast; ring
    have : 2 * K / ε ≤ N := by linarith
    rw [div_le_iff₀ hε] at this
    linarith
  have hm2 : 2 ≤ m := hm
  let A := rcowAlg hm2 hc hN
  refine ⟨A, trivial, trivial, trivial, ⟨⟨mInst m, mInst_wf hm2⟩, rfl, rfl⟩, fun w _ hD => ?_⟩
  have hw : w.1.rays = m := by
    have : (w.1.rays : ℝ) = m := hD
    exact_mod_cast this
  refine ⟨rcow_solves hm2 hc hN w hw, ?_⟩
  rw [rcow_cost]
  show bnd m c N ≤ (⨅ g : Set.Ioi (1 : ℝ), 1 + 2 / (w.1.rays : ℝ) *
    (((g : ℝ) ^ ((w.1.rays : ℝ) : ℝ) - 1) / ((g : ℝ) - 1) / Real.log (g : ℝ))) + ε
  rw [hw]
  have hFg : F ⟨g₀, hg₀⟩ = 1 + 2 / m * ((gp c ^ m - 1) / (gp c - 1) / c) := by
    rw [hgc]; simp only [hF, Real.rpow_natCast, hcdef]
  rw [bnd_eq, ← hFg, hgc]
  have : 2 / (m : ℝ) * ((g₀ ^ m - 1) / (g₀ - 1)) / N = K / N := rfl
  rw [this]
  linarith

#print axioms obligation_Kao1996Randomized_rays_randomized_0

end MobilityMatters.Survey.LinearSearch.SmartCowRays
