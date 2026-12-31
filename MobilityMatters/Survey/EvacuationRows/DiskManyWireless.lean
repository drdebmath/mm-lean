module

public import MobilityMatters.Survey.EvacuationRows.DiskSpread
public import MobilityMatters.Survey.Evacuation.Models.Assumptions.DiskManyWireless
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-!
# `k` wireless robots evacuate the disk by `3 + π/k + O(k^{-4/3})`

[Czyzowicz2014Evacuating] Theorem 10 (algorithm A5), in a simplified form: the two extremal
robots of the first group do not move towards each other (the paper's refinement is not
needed for the order `k^{-4/3}`).

**The two groups** (`gBase`).  With `u = k^{1/3}`, `s = √π/u` and `m = ⌈u²⌉`:

* `m` robots split the arc `[0, L]`, `L = π - 2s`, into pieces of length `aα = L/m ≤ s²`, walk
  to the start of their piece and along the circle (`DiskSpread.arcWalk`);
* the other `n = k - m` robots split the arc `[L, 2π]` (length `π + 2s`) into pieces of
  length `aβ = (π + 2s)/n`, explore them, and then walk back to the centre (`backWalk`).

A robot that finds the exit broadcasts it, and every robot walks straight to it
(`Broadcast.Explore.wireless`).  **The deadline** (`twoGroups_witness`), from the witness time
`τ` at which the robot whose piece contains the exit passes it:

* exit in `[0, L]`: `τ ≤ 1 + aα`; every robot of the first group is on the arc `[0, L]`, within
  the chord `2 cos s` of the exit (`chord_le_two_cos`); a robot of the second group is within
  `1` of the centre and, after `1 + aβ`, approaches it at unit speed (`backWalk_bound`), so it
  arrives by `max(2 + aα, 3 + aβ)`;
* exit in `[L, 2π]`: `τ ≤ 1 + aβ`, and every robot is within the diameter `2`.

So every robot arrives by `max(3 + aβ, 1 + aα + 2 cos s, 2 + aα)`.  With
`cos s ≤ 1 - s²/2 + 5s⁴/96` (`Real.cos_bound`) and `aα ≤ s² = π/u²`, the second term is at most
`3 + (5/48)π²/u⁴`; with `n ≥ u³/2` (`u ≥ 4`), `aβ ≤ π/k + (4π + 8)/u⁴` (`many_bound`).  Below
`k = 64` the spread broadcast (`3 + 2π/k`) is within `(4π + 8)k^{-4/3}` of `3 + π/k`.  So the
row holds with `C = 4π + 8`, for every `k ≥ 1`.
-/

namespace MobilityMatters.Survey.EvacuationRows.DiskManyWireless

open MobilityMatters.Search
open MobilityMatters.Assemble.Search
open MobilityMatters.Assemble.Search.Compose
open MobilityMatters.Assemble.Search.Assumptions
open MobilityMatters.Formalization
open MobilityMatters.Survey.Evacuation
open MobilityMatters.Survey.EvacuationDisk
open MobilityMatters.Survey.EvacuationRows.Split
open MobilityMatters.Survey.EvacuationRows.Broadcast
open MobilityMatters.Survey.EvacuationRows.Tour
open MobilityMatters.Survey.EvacuationRows.DiskSpread

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-! ## Chords and distances in the disk -/

/-- Two points of the circle whose angles differ by at most `π - 2s` are within `2 cos s`. -/
theorem chord_le_two_cos {a b s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ Real.pi / 2)
    (hab : |a - b| ≤ Real.pi - 2 * s) :
    dist (circlePoint a) (circlePoint b) ≤ 2 * Real.cos s := by
  have hsq := dist_circlePoint_sq a b
  have hc : Real.cos (Real.pi - 2 * s) ≤ Real.cos (a - b) := by
    rw [← Real.cos_abs (a - b)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) hab
  rw [Real.cos_pi_sub] at hc
  have hcs : 0 ≤ Real.cos s :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hs1⟩
  have h2 := Real.cos_sq s
  have hd := dist_nonneg (x := circlePoint a) (y := circlePoint b)
  have hle : dist (circlePoint a) (circlePoint b) ^ 2 ≤ (2 * Real.cos s) ^ 2 := by
    rw [hsq]; nlinarith
  by_contra h
  push_neg at h
  nlinarith

/-- If `p ∈ unitDisk`, then the distance from `p` to `0` is at most `1`. -/
theorem dist_zero_le_of_mem {p : E} (hp : p ∈ unitDisk) : dist p 0 ≤ 1 := by
  rwa [unitDisk, Metric.mem_closedBall] at hp

/-- A point of the disk is within `2` of a point of the circle. -/
theorem dist_le_two {p x : E} (hp : p ∈ unitDisk) (hx : x ∈ Metric.sphere (0 : E) 1) :
    dist p x ≤ 2 := by
  have h1 := dist_zero_le_of_mem hp
  have h2 : dist (0 : E) x = 1 := by rw [dist_comm]; exact Metric.mem_sphere.mp hx
  have := dist_triangle p 0 x
  linarith

/-! ## Explore an arc, then back to the centre -/

/-- To the angle `θ`, along the circle until the time `E'`, then straight to the centre. -/
noncomputable def backWalk (θ E' : ℝ) : ℝ → E :=
  glue E' (arcWalk θ) (go (arcWalk θ E') 0)

/-- If `0 ≤ E'`, then `backWalk θ E'` starts at the centre: its value at time `0` is `0`. -/
theorem backWalk_zero {θ E' : ℝ} (hE : 0 ≤ E') : backWalk θ E' 0 = 0 := by
  unfold backWalk
  rw [glue_before _ _ hE, arcWalk_zero]

/-- If `0 ≤ E'`, then `backWalk θ E'` is `1`-Lipschitz (`Lip1`), so its speed is at most unit speed. -/
theorem backWalk_lip {θ E' : ℝ} (hE : 0 ≤ E') : Lip1 (backWalk θ E') :=
  glue_lip hE (arcWalk_lip θ) (go_lip1 _ _) (go_zero _ _)

/-- For every angle `θ`, switch time `E'`, and time `t`, the position `backWalk θ E' t` lies in `unitDisk`. -/
theorem backWalk_mem (θ E' t : ℝ) : backWalk θ E' t ∈ unitDisk := by
  unfold backWalk glue
  split_ifs
  · exact arcWalk_mem _ _
  · exact go_mem (convex_closedBall _ _) (arcWalk_mem _ _) zero_mem_unitDisk _

/-- If `t ≤ E'`, then `backWalk θ E' t` agrees with `arcWalk θ t`: before the switch time, the walk is still along the circle. -/
theorem backWalk_before {θ E' t : ℝ} (h : t ≤ E') : backWalk θ E' t = arcWalk θ t :=
  glue_before _ _ h

/-- **A robot walking back is never late**: it is within `1` of the centre, and after `E'` it
approaches the centre at unit speed. -/
theorem backWalk_bound (θ : ℝ) {E' : ℝ} {x : E} (hx : x ∈ Metric.sphere (0 : E) 1) (τ : ℝ) :
    τ + dist (backWalk θ E' τ) x ≤ max (τ + 1) (E' + 2) := by
  have h0x : dist (0 : E) x = 1 := by rw [dist_comm]; exact Metric.mem_sphere.mp hx
  have htri := dist_triangle (backWalk θ E' τ) 0 x
  by_cases h : τ ≤ E'
  · have := dist_zero_le_of_mem (backWalk_mem θ E' τ)
    have : τ + 2 ≤ E' + 2 := by linarith
    exact le_max_of_le_right (by linarith)
  · have hb : backWalk θ E' τ = go (arcWalk θ E') 0 (τ - E') := by
      unfold backWalk glue; rw [if_neg h]
    have hc1 : dist (arcWalk θ E') 0 ≤ 1 := dist_zero_le_of_mem (arcWalk_mem _ _)
    rw [hb] at htri ⊢
    by_cases h1 : 1 ≤ τ - E'
    · rw [go_reach _ _ (hc1.trans h1), h0x]
      exact le_max_of_le_left le_rfl
    · have hreach : go (arcWalk θ E') 0 1 = 0 := go_reach _ _ hc1
      have hl := go_lip (arcWalk θ E') 0 (τ - E') 1
      rw [hreach, abs_of_nonneg (by linarith)] at hl
      exact le_max_of_le_right (by linarith)

/-! ## The two groups -/

section TwoGroups

variable (k m : ℕ) (L : ℝ)

/-- The piece of the second group. -/
noncomputable def aB : ℝ := (2 * Real.pi - L) / ((k : ℝ) - m)

/-- The angle robot `i` starts from. -/
noncomputable def theta (i : Fin k) : ℝ :=
  if i.val < m then (i.val : ℝ) * (L / m) else L + ((i.val : ℝ) - m) * aB k m L

/-- The motion of robot `i`. -/
noncomputable def gBase (i : Fin k) : ℝ → E :=
  if i.val < m then arcWalk (theta k m L i) else backWalk (theta k m L i) (1 + aB k m L)

/-- **The exploration of the two groups.** -/
noncomputable def twoGroups (hB : 0 ≤ aB k m L) : Explore k where
  D := unitDisk
  c := 0
  base := gBase k m L
  convex := convex_closedBall _ _
  base_zero := fun i => by
    unfold gBase
    split_ifs
    · exact arcWalk_zero _
    · exact backWalk_zero (by linarith)
  base_lip := fun i => by
    unfold gBase
    split_ifs
    · exact arcWalk_lip _
    · exact backWalk_lip (by linarith)
  base_mem := fun i t => by
    unfold gBase
    split_ifs
    · exact arcWalk_mem _ _
    · exact backWalk_mem _ _ _

/-- For every robot `i : Fin k` and time `t`, the base position `gBase k m L i t` lies in `unitDisk`, whether `i` is in the first group (`arcWalk`) or the second group (`backWalk`). -/
theorem gBase_mem (i : Fin k) (t : ℝ) : gBase k m L i t ∈ unitDisk := by
  unfold gBase
  split_ifs
  · exact arcWalk_mem _ _
  · exact backWalk_mem _ _ _

/-- **The witness of the two groups.** -/
theorem twoGroups_witness {s : ℝ} (hm : 1 ≤ m) (hmk : m < k) (hs0 : 0 ≤ s)
    (hs1 : s ≤ Real.pi / 2) (hL : L = Real.pi - 2 * s) (hL0 : 0 < L) {x : E}
    (hx : x ∈ Metric.sphere (0 : E) 1) :
    ∃ τ, 0 ≤ τ ∧ ∃ j, gBase k m L j τ = x ∧ ∀ i, τ + dist (gBase k m L i τ) x ≤
      max (3 + aB k m L) (max (1 + L / m + 2 * Real.cos s) (2 + L / m)) := by
  have hpi := Real.pi_pos
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hmkR : (m : ℝ) < k := by exact_mod_cast hmk
  have hnR : (0 : ℝ) < (k : ℝ) - m := by linarith
  have hP : 0 < 2 * Real.pi - L := by linarith
  have haB : aB k m L = (2 * Real.pi - L) / ((k : ℝ) - m) := rfl
  have haB0 : 0 ≤ aB k m L := by rw [haB]; positivity
  have hLm : 0 ≤ L / m := by positivity
  obtain ⟨σ, h0, h1, hσ⟩ := sphere_angle hx
  by_cases hσL : σ ≤ L
  · obtain ⟨r, hr0, hr1⟩ := exists_piece (k := m) (by omega) hL0 h0 hσL
    let j : Fin k := ⟨r.val, by omega⟩
    have hθj : theta k m L j = (r : ℝ) * (L / m) := by
      unfold theta; rw [if_pos r.isLt]
    have hr0' : theta k m L j ≤ σ := by rw [hθj, ← mul_div_assoc]; exact hr0
    have hr1' : σ ≤ theta k m L j + L / m := by rw [hθj, ← mul_div_assoc]; exact hr1
    refine ⟨1 + (σ - theta k m L j), by linarith, j, ?_, fun i => ?_⟩
    · show gBase k m L j _ = x
      unfold gBase; rw [if_pos r.isLt, arcWalk_hit hr0', hσ]
    · by_cases hi : i.val < m
      · -- a robot of the first group, on the arc `[0, L]`
        have hθi : theta k m L i = (i.val : ℝ) * (L / m) := by unfold theta; rw [if_pos hi]
        have hi1 : (i.val : ℝ) + 1 ≤ m := by exact_mod_cast hi
        have hθi0 : 0 ≤ theta k m L i := by rw [hθi]; positivity
        have hθiL : theta k m L i + L / m ≤ L := by
          rw [hθi]
          have : ((i.val : ℝ) + 1) * (L / m) ≤ m * (L / m) := mul_le_mul_of_nonneg_right hi1 hLm
          rw [mul_div_cancel₀ _ hmR.ne'] at this
          linarith
        have hpos : gBase k m L i (1 + (σ - theta k m L j)) =
            circlePoint (theta k m L i + (σ - theta k m L j)) := by
          unfold gBase; rw [if_pos hi, arcWalk_after _ (by linarith)]
        rw [hpos, ← hσ]
        have hch := chord_le_two_cos (a := theta k m L i + (σ - theta k m L j)) (b := σ) hs0 hs1
          (by rw [abs_le]; constructor <;> linarith)
        have : 1 + (σ - theta k m L j) ≤ 1 + L / m := by linarith
        refine le_max_of_le_right (le_max_of_le_left ?_)
        linarith
      · -- a robot of the second group
        have hpos : gBase k m L i = backWalk (theta k m L i) (1 + aB k m L) := by
          unfold gBase; rw [if_neg hi]
        rw [hpos]
        have hb := backWalk_bound (theta k m L i) (E' := 1 + aB k m L) hx (1 + (σ - theta k m L j))
        have : 1 + (σ - theta k m L j) + 1 ≤ 2 + L / m := by linarith
        rcases le_total (1 + (σ - theta k m L j) + 1) (1 + aB k m L + 2) with h | h
        · rw [max_eq_right h] at hb
          exact le_max_of_le_left (by linarith)
        · rw [max_eq_left h] at hb
          exact le_max_of_le_right (le_max_of_le_right (by linarith))
  · push_neg at hσL
    obtain ⟨r, hr0, hr1⟩ := exists_piece (k := k - m) (by omega) hP
      (σ := σ - L) (by linarith) (by linarith)
    have hn : ((k - m : ℕ) : ℝ) = (k : ℝ) - m := by rw [Nat.cast_sub hmk.le]
    let j : Fin k := ⟨m + r.val, by omega⟩
    have hjm : ¬ (j.val < m) := by show ¬ (m + r.val < m); omega
    have hθj : theta k m L j = L + (r : ℝ) * aB k m L := by
      have hjv : (j.val : ℝ) = m + r.val := by
        show ((m + r.val : ℕ) : ℝ) = _; push_cast; ring
      unfold theta; rw [if_neg hjm, hjv]; ring
    have hr0' : theta k m L j ≤ σ := by
      rw [hθj, haB, ← mul_div_assoc, ← hn]; linarith
    have hr1' : σ ≤ theta k m L j + aB k m L := by
      rw [hθj, haB, ← mul_div_assoc, ← hn]; linarith
    refine ⟨1 + (σ - theta k m L j), by linarith, j, ?_, fun i => ?_⟩
    · show gBase k m L j _ = x
      unfold gBase; rw [if_neg hjm, backWalk_before (by linarith), arcWalk_hit hr0', hσ]
    · have := dist_le_two (gBase_mem k m L i (1 + (σ - theta k m L j))) hx
      exact le_max_of_le_left (by linarith)

end TwoGroups

/-! ## The row -/

/-- A wireless broadcast over an exploration of the disk with a witness bound `T` meets the
row's form. -/
theorem disk_wireless_claim {k : ℕ} (hk : 1 ≤ k) (X : Explore k) (hc : X.c = 0)
    (hD : X.D = unitDisk) (T : ℝ)
    (hwit : ∀ x ∈ Metric.sphere (0 : E) 1, ∃ τ, 0 ≤ τ ∧ ∃ j, X.base j τ = x ∧
      ∀ i, τ + dist (X.base i τ) x ≤ T) :
    RClaimAt Models.model_disk_many_wireless (Bound.exact k) Bound.finite Bound.finite
      (fun _ => True) (fun _ => T) := by
  have hfit : X.FitsParts Models.parts_disk_many_wireless := by
    intro w hw
    obtain ⟨-, hs, hdom, hS⟩ := Tour.disk_facts (P := Models.parts_disk_many_wireless) rfl rfl hw
    obtain ⟨τ, hτ, j, hj, -⟩ := hwit _ hS
    exact ⟨hs.trans hc.symm, hdom.trans hD.symm,
      hD ▸ Metric.sphere_subset_closedBall hS, τ, hτ, j, hj⟩
  let A : Models.model_disk_many_wireless.Algo :=
    ⟨X.wireless T, X.wireless_admissible_parts (P := Models.parts_disk_many_wireless) rfl rfl rfl
      hk T hfit rfl Model.Algorithm.Deterministic.admitsCoinFree⟩
  obtain ⟨w₀, hw₀⟩ := admits_instanceOf_one _ _ A .disk hk hk rfl (disk_ok_instanceOf _ _)
    (by first | trivial | exact ⟨fun _ => one_pos, fun _ => rfl⟩ | exact ⟨fun _ => one_pos, rfl, le_rfl, fun _ _ => rfl⟩)
    (fun h => nomatch h)
  refine ⟨A, fun _ => rfl, trivial, trivial, ⟨w₀, hw₀, trivial⟩, fun w _ _ => ⟨?_, ?_⟩⟩
  · show ∀ i : Fin k, i.val ∉ w.1.faulty → ∃ t, 0 ≤ t ∧ t ≤ T ∧
      ∃ e ∈ w.1.exits, X.wRun w.1.hidden i t = e
    intro i _
    obtain ⟨hex, -, -, hS⟩ := Tour.disk_facts (P := Models.parts_disk_many_wireless) rfl rfl w.2
    obtain ⟨τ, hτ, j, hj, hall⟩ := hwit _ hS
    obtain ⟨t, ht0, htT, ht⟩ := X.wRun_reach_of hτ hj hall i
    exact ⟨t, ht0, htT, w.1.hidden, by rw [hex]; exact Finset.mem_singleton_self _, ht⟩
  · change (X.wireless T).dist.expect (fun _ => T) ≤ T
    rw [SearchDistribution.expect_const]

/-- The spread broadcast: every robot arrives by `3 + 2π/k`. -/
theorem spread_witness {k : ℕ} (hk : 1 ≤ k) {x : E} (hx : x ∈ Metric.sphere (0 : E) 1) :
    ∃ τ, 0 ≤ τ ∧ ∃ j, (spread k).base j τ = x ∧
      ∀ i, τ + dist ((spread k).base i τ) x ≤ 3 + 2 * Real.pi / k := by
  obtain ⟨σ, h0, h1, hσ⟩ := sphere_angle hx
  obtain ⟨r, hr0, hr1⟩ := exists_piece (k := k) (by omega) (by positivity : (0 : ℝ) < 2 * Real.pi)
    h0 h1
  refine ⟨1 + (σ - angle k r), by unfold angle; linarith, r, ?_, fun i => ?_⟩
  · show arcWalk (angle k r) _ = x
    rw [arcWalk_hit (by unfold angle; linarith), hσ]
  · have := dist_le_two (arcWalk_mem (angle k i) (1 + (σ - angle k r))) hx
    show _ + dist (arcWalk (angle k i) _) x ≤ _
    unfold angle at *
    linarith

/-- `k^{1/3}`. -/
noncomputable def cbrt (k : ℕ) : ℝ := (k : ℝ) ^ ((1 : ℝ) / 3)

/-- The cube root `cbrt k` of a natural number `k` is nonnegative as a real number. -/
theorem cbrt_nonneg (k : ℕ) : 0 ≤ cbrt k := Real.rpow_nonneg (Nat.cast_nonneg _) _

/-- Cubing the cube root gives the original natural number: `cbrt k ^ 3 = (k : ℝ)`. -/
theorem cbrt_cube (k : ℕ) : cbrt k ^ 3 = k := by
  unfold cbrt
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
  norm_num

/-- The real power `(k : ℝ) ^ (-(4 : ℝ) / 3)` equals the reciprocal of the fourth power of the cube root, `(cbrt k ^ 4)⁻¹`. -/
theorem rpow_neg_four_thirds (k : ℕ) :
    (k : ℝ) ^ ((-(4 : ℝ)) / (3 : ℝ)) = (cbrt k ^ 4)⁻¹ := by
  unfold cbrt
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_neg
    (Nat.cast_nonneg _)]
  norm_num

/-- **The bound of the two groups**, for `k ≥ 64`. -/
theorem many_bound {k : ℕ} (hk : 64 ≤ k) :
    let u := cbrt k
    let s := Real.sqrt Real.pi / u
    let m := ⌈u ^ 2⌉₊
    let L := Real.pi - 2 * s
    1 ≤ m ∧ m < k ∧ 0 ≤ s ∧ s ≤ Real.pi / 2 ∧ 0 < L ∧ 0 ≤ aB k m L ∧
      max (3 + aB k m L) (max (1 + L / m + 2 * Real.cos s) (2 + L / m)) ≤
        3 + Real.pi / k + (4 * Real.pi + 8) * (cbrt k ^ 4)⁻¹ := by
  intro u s m L
  have hu_def : cbrt k = u := rfl
  rw [hu_def]
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_lt_four
  have hpi3 := Real.pi_gt_three
  have hu0 := cbrt_nonneg k
  have hu3 : u ^ 3 = k := cbrt_cube k
  have hkR : (64 : ℝ) ≤ k := by exact_mod_cast hk
  have hu4 : 4 ≤ u := by
    by_contra h; push_neg at h
    have : u ^ 3 < 4 ^ 3 := by
      apply pow_lt_pow_left₀ h hu0 (by norm_num)
    linarith
  have hupos : 0 < u := by linarith
  -- `√π ≤ 2`
  have hsq : Real.sqrt Real.pi ≤ 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hpi4.le
  have hsqpi : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt hpi.le
  have hs0 : 0 ≤ s := by positivity
  have hs_le : s ≤ 1 / 2 := by
    show Real.sqrt Real.pi / u ≤ 1 / 2
    rw [div_le_iff₀ hupos]; linarith
  have hs2 : s ^ 2 = Real.pi / u ^ 2 := by
    show (Real.sqrt Real.pi / u) ^ 2 = _
    rw [div_pow, hsqpi]
  -- `m = ⌈u²⌉`
  have hm1 : u ^ 2 ≤ m := Nat.le_ceil _
  have hm2 : (m : ℝ) < u ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hmpos : (0 : ℝ) < m := by nlinarith
  have hmk : (m : ℝ) < k := by nlinarith
  have hmkN : m < k := by exact_mod_cast hmk
  have hm1N : 1 ≤ m := by
    have : (1 : ℝ) ≤ m := by nlinarith
    exact_mod_cast this
  have hn : u ^ 3 / 2 ≤ (k : ℝ) - m := by nlinarith
  have hnpos : 0 < (k : ℝ) - m := by nlinarith
  have hL0 : 0 < L := by show 0 < Real.pi - 2 * s; linarith
  have haB : aB k m L = (Real.pi + 2 * s) / ((k : ℝ) - m) := by
    unfold aB; congr 1; show 2 * Real.pi - (Real.pi - 2 * s) = _; ring
  have haB0 : 0 ≤ aB k m L := by rw [haB]; positivity
  -- `L/m ≤ s²`
  have hLm : L / m ≤ s ^ 2 := by
    rw [hs2, div_le_div_iff₀ hmpos (by positivity)]
    have : L ≤ Real.pi := by show Real.pi - 2 * s ≤ _; linarith
    nlinarith
  -- `cos s ≤ 1 - s²/2 + 5 s⁴/96`
  have hcos : Real.cos s ≤ 1 - s ^ 2 / 2 + s ^ 4 * (5 / 96) := by
    have h := Real.cos_bound (x := s) (by rw [abs_of_nonneg hs0]; linarith)
    rw [abs_of_nonneg hs0] at h
    linarith [(abs_le.mp h).2]
  have hs4 : s ^ 4 = Real.pi ^ 2 / u ^ 4 := by
    rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hs2, div_pow]; ring
  have hinv : (0 : ℝ) < (u ^ 4)⁻¹ := by positivity
  have hpik : 0 ≤ Real.pi / k := by positivity
  refine ⟨hm1N, hmkN, hs0, by linarith, hL0, haB0, ?_⟩
  refine max_le ?_ (max_le ?_ ?_)
  · -- `aβ ≤ π/k + (4π + 8)/u⁴`
    suffices hsuff : aB k m L ≤ Real.pi / k + (4 * Real.pi + 8) * (u ^ 4)⁻¹ by linarith
    rw [haB, div_le_iff₀ hnpos]
    have hku : (k : ℝ) = u ^ 3 := hu3.symm
    have e1 : (Real.pi / k + (4 * Real.pi + 8) * (u ^ 4)⁻¹) * ((k : ℝ) - m) =
        Real.pi - Real.pi * m / u ^ 3 + (4 * Real.pi + 8) * ((k : ℝ) - m) / u ^ 4 := by
      rw [hku]; field_simp
    have e2 : Real.pi * m / u ^ 3 ≤ 2 * Real.pi / u := by
      rw [div_le_div_iff₀ (by positivity) hupos]
      have hm2' : (m : ℝ) ≤ 2 * u ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hm2' (mul_nonneg hpi.le hupos.le)]
    have e3 : (4 * Real.pi + 8) / (2 * u) ≤ (4 * Real.pi + 8) * ((k : ℝ) - m) / u ^ 4 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : 0 ≤ 4 * Real.pi + 8 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hn this]
    have e4 : 2 * s ≤ 4 / u := by
      show 2 * (Real.sqrt Real.pi / u) ≤ 4 / u
      rw [mul_div_assoc', div_le_div_iff_of_pos_right hupos]; linarith
    have e5 : (4 * Real.pi + 8) / (2 * u) = 2 * Real.pi / u + 4 / u := by
      field_simp; ring
    linarith
  · -- `1 + aα + 2 cos s ≤ 3 + (5/48)π²/u⁴`
    have h5 : s ^ 4 * (5 / 48) ≤ (4 * Real.pi + 8) * (u ^ 4)⁻¹ := by
      have e : s ^ 4 * (5 / 48) = (Real.pi ^ 2 * (5 / 48)) * (u ^ 4)⁻¹ := by
        rw [hs4]; ring
      rw [e]
      have hp2 : Real.pi ^ 2 ≤ 4 ^ 2 := pow_le_pow_left₀ hpi.le hpi4.le 2
      have : Real.pi ^ 2 * (5 / 48) ≤ 4 * Real.pi + 8 := by linarith
      exact mul_le_mul_of_nonneg_right this hinv.le
    linarith
  · have : s ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ hs0 hs_le 2
    have : 0 ≤ (4 * Real.pi + 8) * (u ^ 4)⁻¹ := by positivity
    linarith

/-- **`obligation_Czyzowicz2014Evacuating_disk_many_wireless_0`** ([Czyzowicz2014Evacuating]
Theorem 10): `3 + π/k + C·k^{-4/3}` for every team `k ≥ 1`, with `C = 4π + 8`. -/
theorem Czyzowicz2014Evacuating_disk_many_wireless_0 :
    Claims.evacuation.obligation_Czyzowicz2014Evacuating_disk_many_wireless_0
      Models.model_disk_many_wireless Models.model_disk_many_wireless_assumptions := by
  refine ⟨4 * Real.pi + 8, fun k hk => ?_⟩
  have hpi := Real.pi_pos
  simp only [rpow_neg_four_thirds]
  by_cases hk64 : 64 ≤ k
  · obtain ⟨hm1, hmk, hs0, hs1, hL0, haB0, hbound⟩ := many_bound hk64
    refine disk_wireless_claim hk (twoGroups k _ _ haB0) rfl rfl _ (fun x hx => ?_)
    obtain ⟨τ, hτ, j, hj, hall⟩ := twoGroups_witness k _ _ hm1 hmk hs0 hs1 rfl hL0 hx
    exact ⟨τ, hτ, j, hj, fun i => (hall i).trans hbound⟩
  · push_neg at hk64
    refine disk_wireless_claim hk (spread k) rfl rfl _ (fun x hx => ?_)
    obtain ⟨τ, hτ, j, hj, hall⟩ := spread_witness hk hx
    refine ⟨τ, hτ, j, hj, fun i => (hall i).trans ?_⟩
    -- `π/k ≤ (4π + 8)/u⁴` for `u < 4`
    have hu0 := cbrt_nonneg k
    have hu3 : cbrt k ^ 3 = k := cbrt_cube k
    have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hk64R : (k : ℝ) < 64 := by exact_mod_cast hk64
    have hu4 : cbrt k < 4 := by
      by_contra h; push_neg at h
      have : (4 : ℝ) ^ 3 ≤ cbrt k ^ 3 := pow_le_pow_left₀ (by norm_num) h 3
      linarith
    have hupos : 0 < cbrt k := by
      rcases hu0.eq_or_lt with h | h
      · rw [← h] at hu3; norm_num at hu3; linarith
      · exact h
    have key : Real.pi / k ≤ (4 * Real.pi + 8) * (cbrt k ^ 4)⁻¹ := by
      rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity), ← hu3]
      have : Real.pi * cbrt k ≤ 4 * Real.pi + 8 := by nlinarith
      have h3 : 0 ≤ cbrt k ^ 3 := by positivity
      nlinarith [mul_le_mul_of_nonneg_right this h3]
    have : 2 * Real.pi / k = Real.pi / k + Real.pi / k := by ring
    linarith

end MobilityMatters.Survey.EvacuationRows.DiskManyWireless
