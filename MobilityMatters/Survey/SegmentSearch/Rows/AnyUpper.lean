module

public import MobilityMatters.Formalization.Bound.SegmentSearch.AnyKnown
public import MobilityMatters.Formalization.Bound.SegmentSearch.AnyUnknown
public import MobilityMatters.Survey.SegmentSearch.DiskEvacuationUpper
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

@[expose] public section

/-!
# The expanding regular polygon: upper bound `1 / cos (π/k)` (task #6820)

[Kranakis2026Segment] Theorem 4.1 (p. 16), the upper bound, by Algorithm 3 and Lemma 4.2 (pp. 16–17):
robot `i` of `k ≥ 3` walks straight at speed one in direction `2πi/k`, and only the segments between
cyclic neighbours are used. The team does not use the target's distance, so the known-distance row
follows from the unknown-distance row.

* Detection (`polyTeam_mem`): with `β = π/k`, the target at offset `φ` from its sector's bisector is
  the point with weight `sin (β+φ) / (2 sin β cos φ)` on the sector's edge at time `d cos φ / cos β`.
* No earlier detection (`polyTeam_le`): every robot's direction projects onto the bisector by at most
  `cos β` (`cos_vertex_le`), so a segment seen at time `t` has projection at most `t cos β`. This is
  a change of proof route only: the paper argues by the closed sector containing each edge, and the
  projection covers all pairs of robots at once.

Optimality (the equalities with `CR*` in Theorem 4.1) is not proved here: the matching lower bound is
task #6821.

## Table (source → Lean name → status)

| Source | Lean name | Status |
|---|---|---|
| (51) and Algorithm 3 (p. 16) | `dirTraj`, `polyTeam` | DEFINED |
| Lemma 4.2, (52) (p. 16), exact discovery time | `polyTeam_detTime`, `exists_sector` | PROVED |
| Lemma 4.2 (p. 16), ratio attained on every bisector | `polyTeam_ratio_bisector` | PROVED |
| Theorem 4.1 (p. 16), upper bound, unknown distance | `obligation_Kranakis2026Segment_any_unknown_0_discharged` | PROVED |
| Theorem 4.1 (p. 16), upper bound, known distance | `obligation_Kranakis2026Segment_any_known_0_discharged` | PROVED |
| Theorem 4.1, lower bounds (Lemmas 4.4 and 4.5, pp. 17–18) | — | NOT FORMALISED here (task #6821) |
-/

namespace MobilityMatters.Assemble.SegmentSearch
open MobilityMatters.Formalization Set Real
noncomputable section

/-- Straight motion from the origin at speed one in direction `θ`. -/
def dirTraj (θ : ℝ) : Traj where
  pos t := pt (t * cos θ) (t * sin θ)
  start := pt_ext (by simp) (by simp)
  lip := lip_of_pt fun s t => le_of_eq (by
    linear_combination (s - t) ^ 2 * sin_sq_add_cos_sq θ)

/-- Algorithm 3: robot `i` walks in direction `2πi/k`. -/
def polyTeam (k : ℕ) : Team k := fun i => dirTraj (2 * i.val * (π / k))

/-- The cyclic successor of robot `i` stands in direction `2π(i+1)/k`, also at the wraparound. -/
theorem polyTeam_next {k : ℕ} (i j : Fin k) (h : j.val = (i.val + 1) % k) (t : ℝ) :
    (polyTeam k j).pos t
      = pt (t * cos (2 * (i.val + 1) * (π / k))) (t * sin (2 * (i.val + 1) * (π / k))) := by
  have hk : (k : ℝ) ≠ 0 := by
    have := i.isLt
    exact_mod_cast (by omega : k ≠ 0)
  rcases Nat.lt_or_ge (i.val + 1) k with hi | hi
  · rw [Nat.mod_eq_of_lt hi] at h
    simp [polyTeam, dirTraj, h]
  · have he : i.val + 1 = k := by have := i.isLt; omega
    rw [he, Nat.mod_self] at h
    have hr : (i.val : ℝ) + 1 = k := by exact_mod_cast he
    have ha : 2 * (k : ℝ) * (π / k) = 2 * π := by field_simp
    simp [polyTeam, dirTraj, h, hr, ha]

/-- Every vertex direction projects onto a sector bisector by at most `cos (π/k)`. -/
theorem cos_vertex_le {k : ℕ} (i j : Fin k) :
    cos (2 * j.val * (π / k) - (2 * i.val + 1) * (π / k)) ≤ cos (π / k) := by
  have hi := i.isLt
  have hj := j.isLt
  have hk : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hb : 0 < π / k := div_pos pi_pos hk
  have hkb : (k : ℝ) * (π / k) = π := by field_simp
  set b := π / (k : ℝ)
  have hid : cos b - cos (2 * j.val * b - (2 * i.val + 1) * b)
      = 2 * (sin (((j.val : ℝ) - i.val) * b) * sin (((j.val : ℝ) - i.val - 1) * b)) := by
    rw [cos_sub_cos]
    rw [show (b + (2 * j.val * b - (2 * i.val + 1) * b)) / 2 = ((j.val : ℝ) - i.val) * b by ring,
      show (b - (2 * j.val * b - (2 * i.val + 1) * b)) / 2
        = -(((j.val : ℝ) - i.val - 1) * b) by ring, sin_neg]
    ring
  have hir : (0 : ℝ) ≤ i.val := by positivity
  have hjr : (0 : ℝ) ≤ j.val := by positivity
  have hik : (i.val : ℝ) + 1 ≤ k := by exact_mod_cast hi
  have hjk : (j.val : ℝ) + 1 ≤ k := by exact_mod_cast hj
  have hs : 0 ≤ sin (((j.val : ℝ) - i.val) * b) * sin (((j.val : ℝ) - i.val - 1) * b) := by
    rcases Nat.lt_or_ge i.val j.val with h | h
    · have h' : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast h
      exact mul_nonneg
        (sin_nonneg_of_nonneg_of_le_pi (by nlinarith) (by nlinarith))
        (sin_nonneg_of_nonneg_of_le_pi (by nlinarith) (by nlinarith))
    · have h' : (j.val : ℝ) ≤ i.val := by exact_mod_cast h
      exact mul_nonneg_of_nonpos_of_nonpos
        (sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith) (by nlinarith))
        (sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith) (by nlinarith))
  linarith

/-- For `k ≥ 3` the half-angle `β = π/k` of a sector lies strictly between `0` and `π/2`. -/
theorem beta_bounds {k : ℕ} (hk : 3 ≤ k) : 0 < π / (k : ℝ) ∧ π / (k : ℝ) < π / 2 := by
  have h3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  exact ⟨div_pos pi_pos (by linarith), div_lt_div_of_pos_left pi_pos (by norm_num) (by linarith)⟩

/-- `cos (π/k) > 0` for `k ≥ 3`. -/
theorem cos_beta_pos {k : ℕ} (hk : 3 ≤ k) : 0 < cos (π / (k : ℝ)) := by
  obtain ⟨h0, h1⟩ := beta_bounds hk
  exact cos_pos_of_mem_Ioo ⟨by linarith, h1⟩

/-- The point at distance `d` whose direction is `φ` past the bisector of sector `i`. -/
def sectorPt (k i : ℕ) (d φ : ℝ) : P :=
  pt (d * cos ((2 * i + 1) * (π / k) + φ)) (d * sin ((2 * i + 1) * (π / k) + φ))

/-- The cyclic edge of the sector contains the target at time `d cos φ / cos (π/k)`. -/
theorem polyTeam_mem {k : ℕ} (hk : 3 ≤ k) (i : Fin k) {d φ : ℝ} (hd : 0 < d)
    (hφ : |φ| ≤ π / k) :
    d * cos φ / cos (π / k) ∈ detectionTimes .cyclic (polyTeam k) (sectorPt k i d φ) := by
  obtain ⟨hb0, hb1⟩ := beta_bounds hk
  have hcb := cos_beta_pos hk
  obtain ⟨h1, h2⟩ := abs_le.1 hφ
  let j : Fin k := ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩
  have hij : i ≠ j := by
    intro h
    have h := congrArg Fin.val h
    have hi := i.isLt
    simp only [j] at h
    rcases Nat.lt_or_ge (i.val + 1) k with h' | h'
    · rw [Nat.mod_eq_of_lt h'] at h; omega
    · rw [show i.val + 1 = k by omega, Nat.mod_self] at h; omega
  have hnext := polyTeam_next i j rfl (d * cos φ / cos (π / k))
  have hself : (polyTeam k i).pos (d * cos φ / cos (π / k))
      = pt (d * cos φ / cos (π / k) * cos (2 * i.val * (π / k)))
          (d * cos φ / cos (π / k) * sin (2 * i.val * (π / k))) := rfl
  set b := π / (k : ℝ)
  have hcf : 0 < cos φ := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsb : 0 < sin b := sin_pos_of_pos_of_lt_pi hb0 (by linarith)
  have hD : 0 < 2 * sin b * cos φ := by positivity
  have hp : 0 ≤ sin (b + φ) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hm : 0 ≤ sin (b - φ) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hsum : sin (b + φ) + sin (b - φ) = 2 * sin b * cos φ := by
    rw [sin_add, sin_sub]; ring
  refine ⟨by positivity, i, j, ⟨hij, Or.inr (Or.inl rfl)⟩, sin (b + φ) / (2 * sin b * cos φ),
    ⟨by positivity, (div_le_one hD).2 (by linarith)⟩, ?_⟩
  rw [hnext, hself]
  have e1 : 2 * (i.val : ℝ) * b = (2 * i.val + 1) * b - b := by ring
  have e2 : 2 * ((i.val : ℝ) + 1) * b = (2 * i.val + 1) * b + b := by ring
  rw [e1, e2, sectorPt]
  generalize (2 * (i.val : ℝ) + 1) * b = ψ
  refine pt_ext ?_ ?_
  · simp only [pt_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [cos_add, cos_sub, cos_add, sin_add]
    field_simp
    ring
  · simp only [pt_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [sin_add, sin_sub, sin_add, sin_add]
    field_simp
    ring

/-- No segment between two robots contains the target earlier, for either visibility. -/
theorem polyTeam_le {k : ℕ} (hk : 3 ≤ k) (vis : Vis) (i : Fin k) {d φ t : ℝ}
    (ht : t ∈ detectionTimes vis (polyTeam k) (sectorPt k i d φ)) :
    d * cos φ / cos (π / k) ≤ t := by
  obtain ⟨h0, p, q, -, a, ⟨ha0, ha1⟩, hx⟩ := ht
  have hp := cos_vertex_le i p
  have hq := cos_vertex_le i q
  rw [div_le_iff₀ (cos_beta_pos hk)]
  have hx0 := congrArg (fun v : P => v 0) hx
  have hx1 := congrArg (fun v : P => v 1) hx
  simp only [sectorPt, polyTeam, dirTraj, pt, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Fin.isValue, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at hx0 hx1
  set b := π / (k : ℝ)
  set ψ := (2 * (i.val : ℝ) + 1) * b
  have key : d * cos φ = (1 - a) * t * cos (2 * p.val * b - ψ) + a * t * cos (2 * q.val * b - ψ) := by
    have hφ : cos φ = cos (ψ + φ) * cos ψ + sin (ψ + φ) * sin ψ := by
      rw [← cos_sub]; congr 1; ring
    rw [hφ, cos_sub, cos_sub]
    linear_combination cos ψ * hx0 + sin ψ * hx1
  rw [key]
  have h1 := mul_le_mul_of_nonneg_left hp (mul_nonneg (sub_nonneg.2 ha1) h0)
  have h2 := mul_le_mul_of_nonneg_left hq (mul_nonneg ha0 h0)
  nlinarith

/-- [Kranakis2026Segment] Lemma 4.2, (52) (p. 16): the first detection time of a target at distance
`d` and offset `φ` from the bisector of its sector is exactly `d cos φ / cos (π/k)`. -/
theorem polyTeam_detTime {k : ℕ} (hk : 3 ≤ k) (i : Fin k) {d φ : ℝ} (hd : 0 < d)
    (hφ : |φ| ≤ π / k) :
    detTime .cyclic (polyTeam k) (sectorPt k i d φ) = d * cos φ / cos (π / k) :=
  (detTime_isLeast ⟨_, polyTeam_mem hk i hd hφ⟩).unique
    ⟨polyTeam_mem hk i hd hφ, fun _ ht => polyTeam_le hk .cyclic i ht⟩

/-- The point `sectorPt k i d φ` is at distance `d` from the origin. -/
theorem norm_sectorPt (k i : ℕ) {d : ℝ} (hd : 0 ≤ d) (φ : ℝ) : ‖sectorPt k i d φ‖ = d := by
  rw [sectorPt, norm_pt, show ∀ a : ℝ, (d * cos a) ^ 2 + (d * sin a) ^ 2 = d ^ 2 from
    fun a => by linear_combination d ^ 2 * sin_sq_add_cos_sq a, Real.sqrt_sq hd]

/-- Lemma 4.2 (p. 16), last sentence: the ratio `1 / cos (π/k)` is attained on every bisector. -/
theorem polyTeam_ratio_bisector {k : ℕ} (hk : 3 ≤ k) (i : Fin k) {d : ℝ} (hd : 0 < d) :
    detTime .cyclic (polyTeam k) (sectorPt k i d 0) / ‖sectorPt k i d 0‖ = 1 / cos (π / k) := by
  rw [polyTeam_detTime hk i hd (by simpa using (beta_bounds hk).1.le), norm_sectorPt k i hd.le,
    cos_zero]
  field_simp

/-- Every point has a sector and an offset of at most `π/k` from its bisector. -/
theorem exists_sector {k : ℕ} (hk : 3 ≤ k) (x : P) :
    ∃ (i : Fin k) (φ : ℝ), |φ| ≤ π / k ∧ x = sectorPt k i ‖x‖ φ := by
  obtain ⟨hb0, -⟩ := beta_bounds hk
  have hkb : (k : ℝ) * (π / k) = π := by
    have : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    field_simp
  obtain ⟨θ, h0, h2, hθ⟩ : ∃ θ : ℝ, 0 ≤ θ ∧ θ < 2 * π ∧
      x = pt (‖x‖ * cos θ) (‖x‖ * sin θ) := by
    let z : ℂ := ⟨x 0, x 1⟩
    have hz : ‖z‖ = ‖x‖ := by
      conv_rhs => rw [eq_pt x, norm_pt]
      rw [Complex.norm_def, Complex.normSq_mk]; congr 1; ring
    have hc : ‖x‖ * cos z.arg = x 0 := by rw [← hz, Complex.norm_mul_cos_arg]
    have hs : ‖x‖ * sin z.arg = x 1 := by rw [← hz, Complex.norm_mul_sin_arg]
    have hlo := Complex.neg_pi_lt_arg z
    have hhi := Complex.arg_le_pi z
    rcases le_or_gt 0 z.arg with h | h
    · exact ⟨z.arg, h, by linarith [pi_pos], by rw [hc, hs]; exact eq_pt x⟩
    · exact ⟨z.arg + 2 * π, by linarith, by linarith, by
        rw [cos_add_two_pi, sin_add_two_pi, hc, hs]; exact eq_pt x⟩
  have h2b : 0 < 2 * (π / k) := by linarith
  set b := π / (k : ℝ)
  have hfl := Nat.floor_le (div_nonneg h0 h2b.le)
  have hlt := Nat.lt_floor_add_one (θ / (2 * b))
  rw [le_div_iff₀ h2b] at hfl
  rw [div_lt_iff₀ h2b] at hlt
  have hik : ⌊θ / (2 * b)⌋₊ < k := by
    rw [Nat.floor_lt (div_nonneg h0 h2b.le), div_lt_iff₀ h2b]
    linarith
  refine ⟨⟨_, hik⟩, θ - (2 * (⌊θ / (2 * b)⌋₊ : ℝ) + 1) * b, abs_le.2 ⟨?_, ?_⟩, ?_⟩
  · linarith
  · linarith
  · have e : (2 * (⌊θ / (2 * b)⌋₊ : ℝ) + 1) * b + (θ - (2 * (⌊θ / (2 * b)⌋₊ : ℝ) + 1) * b) = θ := by
      ring
    change x = pt (‖x‖ * cos ((2 * (⌊θ / (2 * b)⌋₊ : ℝ) + 1) * b
      + (θ - (2 * (⌊θ / (2 * b)⌋₊ : ℝ) + 1) * b))) (‖x‖ * sin ((2 * (⌊θ / (2 * b)⌋₊ : ℝ) + 1) * b
      + (θ - (2 * (⌊θ / (2 * b)⌋₊ : ℝ) + 1) * b)))
    rw [e]; exact hθ

/-- Theorem 4.1 (p. 16), upper bound, for each target: it is detected with ratio at most `1 / cos (π/k)`. -/
theorem polyTeam_upper {k : ℕ} (hk : 3 ≤ k) {x : P} (hx : x ≠ 0) :
    Detects .cyclic (polyTeam k) x ∧
      detTime .cyclic (polyTeam k) x / ‖x‖ ≤ 1 / cos (π / k) := by
  obtain ⟨i, φ, hφ, he⟩ := exists_sector hk x
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hT := polyTeam_detTime hk i hn hφ
  have hD := polyTeam_mem hk i hn hφ
  rw [← he] at hT hD
  refine ⟨⟨_, hD⟩, ?_⟩
  rw [hT, div_le_iff₀ hn, div_mul_eq_mul_div, one_mul]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hn.le (cos_le_one φ)) (cos_beta_pos hk).le

/-- Theorem 4.1 (p. 16), upper bound at unknown distance, for every assumption list. -/
theorem any_unknown_upper {k : ℕ} (hk : 3 ≤ k) (a : Assumptions) :
    RClaim (modelUnknown .cyclic k a) (Bound.exact k) Bound.finite Bound.finite
      (RBound.atMost (1 / cos (π / k))) :=
  ⟨polyTeam k, fun _ => rfl, trivial, trivial, fun w => (polyTeam_upper hk w.property).2,
    ⟨⟨sectorPt k 0 1 0, fun h => by
      have := norm_sectorPt k 0 zero_le_one 0
      rw [h, norm_zero] at this
      exact zero_ne_one this⟩, trivial⟩, fun w _ => (polyTeam_upper hk w.property).1⟩

/-- A solver for unknown distance is one for every known distance, at the same ratio. -/
theorem known_of_unknown {vis : Vis} {k : ℕ} {d r : ℝ} (hd : 0 < d) {a a' : Assumptions}
    (h : RClaim (modelUnknown vis k a) (Bound.exact k) Bound.finite Bound.finite
      (RBound.atMost r)) :
    RClaim (modelKnown vis k d a') (Bound.exact k) Bound.finite Bound.finite
      (RBound.atMost r) := by
  obtain ⟨T, -, -, -, hc, -, hs⟩ := h
  have hne : ∀ w : {x : P // ‖x‖ = d}, w.val ≠ 0 := fun w h => by
    have := w.property
    rw [h, norm_zero] at this
    exact hd.ne this
  refine ⟨T, fun _ => rfl, trivial, trivial, fun w => ?_,
    ⟨⟨sectorPt k 0 d 0, norm_sectorPt k 0 hd.le 0⟩, trivial⟩, fun w _ => hs ⟨w.val, hne w⟩ trivial⟩
  have h1 : detTime vis T w.val / ‖w.val‖ ≤ r := hc ⟨w.val, hne w⟩
  have h2 : ‖w.val‖ = d := w.property
  rw [h2] at h1
  exact h1

end
end MobilityMatters.Assemble.SegmentSearch

namespace Claims.segment_search
open MobilityMatters.Assemble.SegmentSearch

/-- [Kranakis2026Segment] Theorem 4.1 (p. 16), upper bound, unknown distance, `k ≥ 3`. -/
theorem obligation_Kranakis2026Segment_any_unknown_0_discharged :
    obligation_Kranakis2026Segment_any_unknown_0_at_model :=
  fun _ hk => any_unknown_upper hk _

/-- [Kranakis2026Segment] Theorem 4.1 (p. 16), upper bound, known distance, from the unknown row. -/
theorem obligation_Kranakis2026Segment_any_known_0_discharged :
    obligation_Kranakis2026Segment_any_known_0_at_model :=
  fun k hk _ hd => known_of_unknown hd
    (obligation_Kranakis2026Segment_any_unknown_0_discharged k hk)

end Claims.segment_search
