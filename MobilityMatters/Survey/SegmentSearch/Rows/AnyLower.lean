module

public import MobilityMatters.Formalization.Bound.SegmentSearch.AnyKnown
public import MobilityMatters.Formalization.Bound.SegmentSearch.AnyUnknown
public import MobilityMatters.Survey.SegmentSearch.DiskEvacuationUpper
public import Mathlib.Algebra.Order.ToIntervalMod
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

/-!
# Segment search by `k ≥ 3` robots: the lower bound `1 / cos (π / k)` (task #6821)

[Kranakis2026Segment] Theorem 4.1 (p. 16), the lower bound, over `modelKnown .all k d` and
`modelUnknown .all k` of `Assemble/SegmentSearch/Model.lean`: the target is seen on the segment
of any two robots. The proof follows Lemma 4.4 (p. 17, a team that sees `d • u` has a robot that
touched the tangent line at `d • u`) and Lemma 4.5 (p. 18, `k ≥ 4`). Lemma 4.5 covers only
`k ≥ 4`; for `k = 3` the source cites [Dobrev2020Shoreline] Theorem 1 (p. 84), which is proved
here at every known distance `d`.

## Table (source → Lean name → status)

| Source | Lean name | Status |
|---|---|---|
| [Kranakis2026Segment] Lemma 4.4 (p. 17), reduction to a line | `contact_of_seenAt` | PROVED |
| [Kranakis2026Segment] Lemma 4.5 (p. 18), the empty cone of angle `2π/k` | `empty_cone` | PROVED |
| [Kranakis2026Segment] Lemma 4.5 (p. 18), `k ≥ 4`, known `d` | `known_lower_of_four_le` | PROVED |
| [Dobrev2020Shoreline] Lemma 2 (p. 84), one robot touches two tangents at angle `2π/3` | `two_contacts` | PROVED |
| [Dobrev2020Shoreline] Theorem 1 (p. 84), three robots, bound `2` | `shoreline_three` | PROVED |
| [Kranakis2026Segment] Thm 4.1 (p. 16), lower bound, `k = 3`, known `d` | `known_lower_three` | PROVED |
| [Kranakis2026Segment] Thm 4.1 (p. 16), lower bound, known `d`, every `k ≥ 3` | `obligation_lb_Kranakis2026Segment_any_known_0_discharged` | PROVED |
| [Kranakis2026Segment] Thm 4.1 (p. 16), lower bound, unknown distance, every `k ≥ 3` | `obligation_lb_Kranakis2026Segment_any_unknown_0_discharged` | PROVED |
| [Kranakis2026Segment] Thm 4.1, upper bound | — | NOT FORMALISED here (task #6820) |

## Deviations from the source proofs (no statement changes)

* Lemma 4.5: the monotonicity argument by a derivative is replaced by a linear inequality in the
  frame of the cone's boundary ray (`cone_estimate`), using `sin (π/k) ≤ cos (π/k)`, i.e. `k ≥ 4`.
  The empty cone is found among `k` disjoint cones, one of which has a boundary ray through
  robot `0`, instead of by sorting the robots' angles.
* [Dobrev2020Shoreline] Theorem 1: the reflection of the second tangent is replaced by an
  inequality that uses `‖x + y‖ = 1` for unit vectors at angle `2π/3`.
* The unknown-distance row is derived from the known-distance row at `d = 1`; the source goes
  through shoreline search at unknown distance (Theorem 4.3).
-/

namespace MobilityMatters.Assemble.SegmentSearch
open MobilityMatters.Formalization Set
noncomputable section

private theorem norm_pos_le' (p : Traj) {t : ℝ} (ht : 0 ≤ t) : ‖p.pos t‖ ≤ t := by
  simpa [p.start, dist_zero_right, Real.dist_eq, abs_of_nonneg ht] using p.lip.dist_le_mul t 0

private theorem norm_sub_le' (p : Traj) {s t : ℝ} (h : s ≤ t) :
    ‖p.pos t - p.pos s‖ ≤ t - s := by
  simpa [dist_eq_norm, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 h)] using
    p.lip.dist_le_mul t s

private theorem inner_coord (x y : P) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

private theorem norm_sq_coord (x : P) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_coord]; ring

private theorem inner_le_of_unit {u p : P} {r : ℝ} (hu : ‖u‖ = 1) (hp : ‖p‖ ≤ r) :
    inner ℝ u p ≤ r := by
  have := real_inner_le_norm u p
  rw [hu, one_mul] at this
  exact this.trans hp

/-- [Kranakis2026Segment] Lemma 4.4 (p. 17): if the target `d • u` is seen at time `t`, some robot
has touched the line `⟨u, ·⟩ = d`, tangent to the circle of radius `d` at the target, by time `t`. -/
theorem contact_of_seenAt {k : ℕ} {vis : Vis} {T : Team k} {u : P} {d t : ℝ} (hd : 0 < d)
    (hu : ‖u‖ = 1) (ht : 0 ≤ t) (h : seenAt vis T (d • u) t) :
    ∃ i, ∃ s ∈ Icc (0 : ℝ) t, inner ℝ u ((T i).pos s) = d := by
  obtain ⟨i, j, _, a, ha, hx⟩ := h
  have hsum : d = (1 - a) * inner ℝ u ((T i).pos t) + a * inner ℝ u ((T j).pos t) := by
    have := congrArg (fun z => inner ℝ u z) hx
    simpa [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hu] using this
  have key : ∃ m, d ≤ inner ℝ u ((T m).pos t) := by
    by_contra hcon
    push Not at hcon
    have h1 := hcon i
    have h2 := hcon j
    rcases ha.1.eq_or_lt with h0 | h0
    · rw [← h0] at hsum; linarith
    · nlinarith [mul_le_mul_of_nonneg_left h1.le (sub_nonneg.2 ha.2), mul_lt_mul_of_pos_left h2 h0]
  obtain ⟨m, hm⟩ := key
  have hc : ContinuousOn (fun s => inner ℝ u ((T m).pos s)) (Icc 0 t) :=
    (continuous_const.inner (T m).lip.continuous).continuousOn
  obtain ⟨s, hs, hs'⟩ := intermediate_value_Icc ht hc
    (show d ∈ Icc _ _ from ⟨by simpa [(T m).start] using hd.le, hm⟩)
  exact ⟨m, s, hs, hs'⟩

/-- The unit vector at angle `α`. -/
def dir (α : ℝ) : P := pt (Real.cos α) (Real.sin α)

private theorem norm_dir (α : ℝ) : ‖dir α‖ = 1 := by
  rw [dir, norm_pt, Real.cos_sq_add_sin_sq, Real.sqrt_one]

private theorem inner_dir (α β r : ℝ) :
    inner ℝ (dir α) (r • dir β) = r * Real.cos (β - α) := by
  rw [inner_coord, Real.cos_sub]; simp [dir]; ring

/-- Polar coordinates with the angle measured from `φ`, in `[0, 2π)`. -/
private theorem polar (φ : ℝ) (q : P) :
    ∃ r ψ : ℝ, 0 ≤ r ∧ 0 ≤ ψ ∧ ψ < 2 * Real.pi ∧ q = r • dir (φ + ψ) := by
  let z : ℂ := ⟨q 0, q 1⟩
  have hmem := toIcoMod_mem_Ico Real.two_pi_pos 0 (z.arg - φ)
  have hang : φ + toIcoMod Real.two_pi_pos 0 (z.arg - φ) =
      z.arg - (toIcoDiv Real.two_pi_pos 0 (z.arg - φ) : ℤ) * (2 * Real.pi) := by
    rw [toIcoMod, zsmul_eq_mul]; ring
  refine ⟨‖z‖, toIcoMod Real.two_pi_pos 0 (z.arg - φ), norm_nonneg _, hmem.1,
    by simpa using hmem.2, ?_⟩
  rw [hang]
  apply pt_ext
  · change q 0 = ‖z‖ * Real.cos _
    rw [Real.cos_sub_int_mul_two_pi]
    exact (Complex.norm_mul_cos_arg z).symm
  · change q 1 = ‖z‖ * Real.sin _
    rw [Real.sin_sub_int_mul_two_pi]
    exact (Complex.norm_mul_sin_arg z).symm

/-- An angle in `[0, 2π)` satisfying the two half-plane conditions of the cone
`(j w, (j + 1) w)` lies in that interval. -/
private theorem cone_index {w ψ : ℝ} {j : ℕ} (hw : 0 < w)
    (hj : (j + 1 : ℝ) * w ≤ 2 * Real.pi) (h0 : 0 ≤ ψ) (h2 : ψ < 2 * Real.pi)
    (hs : 0 < Real.sin (ψ - j * w)) (hs' : Real.sin (ψ - (j + 1) * w) < 0) :
    j * w < ψ ∧ ψ < (j + 1) * w := by
  have hπ := Real.pi_pos
  have hjw : 0 ≤ (j : ℝ) * w := by positivity
  have e : (j + 1 : ℝ) * w = j * w + w := by ring
  rw [e] at hj hs' ⊢
  constructor
  · by_contra hc
    push Not at hc
    have h1 : ψ - j * w < -Real.pi := by
      by_contra h
      push Not at h
      exact absurd (Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) h) (not_le.2 hs)
    have h3 : 0 ≤ Real.sin (ψ - (j * w + w) + 2 * Real.pi) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    rw [Real.sin_add_two_pi] at h3
    linarith
  · by_contra hc
    push Not at hc
    have h1 : ψ - j * w < Real.pi := by
      by_contra h
      push Not at h
      have h3 : 0 ≤ Real.sin (ψ - j * w - Real.pi) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      rw [Real.sin_sub_pi] at h3
      linarith
    have h3 : 0 ≤ Real.sin (ψ - (j * w + w)) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    linarith

private theorem cone_of_neg {b φ r ψ : ℝ} {j : ℕ} (hb : 0 < b)
    (hj : (j + 1 : ℝ) * (2 * b) ≤ 2 * Real.pi) (hr : 0 ≤ r) (h0 : 0 ≤ ψ)
    (h2 : ψ < 2 * Real.pi)
    (hp : inner ℝ (dir (φ + b + j * (2 * b) + b + Real.pi / 2)) (r • dir (φ + ψ)) < 0)
    (hm : inner ℝ (dir (φ + b + j * (2 * b) - b - Real.pi / 2)) (r • dir (φ + ψ)) < 0) :
    j * (2 * b) < ψ ∧ ψ < (j + 1) * (2 * b) := by
  rw [inner_dir] at hp hm
  rw [show φ + ψ - (φ + b + j * (2 * b) + b + Real.pi / 2) =
    ψ - (j + 1) * (2 * b) - Real.pi / 2 by ring, Real.cos_sub_pi_div_two] at hp
  rw [show φ + ψ - (φ + b + j * (2 * b) - b - Real.pi / 2) =
    ψ - j * (2 * b) + Real.pi / 2 by ring, Real.cos_add_pi_div_two] at hm
  refine cone_index (by linarith) hj h0 h2 ?_ ?_
  · by_contra h
    push Not at h
    nlinarith [mul_nonneg hr (neg_nonneg.2 h)]
  · by_contra h
    push Not at h
    nlinarith [mul_nonneg hr h]

/-- [Kranakis2026Segment] Lemma 4.5 (p. 18), the empty cone: for `k ≥ 4` points of the plane some
open cone with apex `O` and half-angle `π / k` contains none of them. Outside the cone about
`dir θ` means on the outer side of one of its two boundary rays. -/
theorem empty_cone {k : ℕ} (hk : 4 ≤ k) (q : Fin k → P) :
    ∃ θ : ℝ, ∀ i,
      0 ≤ inner ℝ (dir (θ + Real.pi / k + Real.pi / 2)) (q i) ∨
      0 ≤ inner ℝ (dir (θ - Real.pi / k - Real.pi / 2)) (q i) := by
  have hk4 : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  set b := Real.pi / k with hbdef
  have hb : 0 < b := div_pos Real.pi_pos hk0
  have hkb : (k : ℝ) * b = Real.pi := by rw [hbdef]; field_simp
  have hj (j : Fin k) : ((j : ℕ) + 1 : ℝ) * (2 * b) ≤ 2 * Real.pi := by
    have : ((j : ℕ) + 1 : ℝ) ≤ k := by exact_mod_cast j.isLt
    nlinarith
  let z : Fin k := ⟨0, by omega⟩
  obtain ⟨r₀, φ, hr₀, _, _, hq₀⟩ := polar 0 (q z)
  rw [zero_add] at hq₀
  by_contra hcon
  push Not at hcon
  choose g hg using fun j : Fin k => hcon (φ + b + (j : ℕ) * (2 * b))
  have hinj : Function.Injective g := by
    intro j j' hjj
    obtain ⟨r, ψ, hr, h0, h2, hq⟩ := polar φ (q (g j))
    have h1 := hg j
    have h1' := hg j'
    rw [← hjj] at h1'
    rw [hq] at h1 h1'
    have c := cone_of_neg hb (hj j) hr h0 h2 h1.1 h1.2
    have c' := cone_of_neg hb (hj j') hr h0 h2 h1'.1 h1'.2
    have a1 : ((j : ℕ) : ℝ) < (j' : ℕ) + 1 :=
      lt_of_mul_lt_mul_right (c.1.trans c'.2) (by linarith)
    have a2 : ((j' : ℕ) : ℝ) < (j : ℕ) + 1 :=
      lt_of_mul_lt_mul_right (c'.1.trans c.2) (by linarith)
    have a1' : (j : ℕ) < (j' : ℕ) + 1 := by exact_mod_cast a1
    have a2' : (j' : ℕ) < (j : ℕ) + 1 := by exact_mod_cast a2
    exact Fin.ext (by omega)
  obtain ⟨j, hjz⟩ := (Finite.injective_iff_surjective.1 hinj) z
  have h1 := hg j
  rw [hjz, hq₀, show dir φ = dir (φ + 0) by rw [add_zero]] at h1
  have c := cone_of_neg hb (hj j) hr₀ le_rfl Real.two_pi_pos h1.1 h1.2
  have : 0 ≤ ((j : ℕ) : ℝ) * (2 * b) := by positivity
  linarith [c.1]

/-- The contact estimate of Lemma 4.5: `A`, `B` are the coordinates of the contact point (reached
at time `s`) along the boundary ray of the cone and along its outward normal. -/
private theorem cone_estimate {A B s t c σ : ℝ} (hc : 0 < c) (hσ : 0 ≤ σ) (hσc : σ ≤ c)
    (hs : 0 ≤ s) (hst : s < t) (hAB : A ^ 2 + B ^ 2 ≤ s ^ 2) (hB : -B ≤ t - s) :
    c * A - σ * B < c * t := by
  have hA : A ≤ s := by nlinarith [sq_nonneg B]
  rcases le_or_gt 0 B with h | h
  · nlinarith [mul_nonneg hσ h]
  · have hA' : A < s := by nlinarith [mul_pos_of_neg_of_neg h h]
    nlinarith [mul_le_mul_of_nonneg_right hσc (neg_nonneg.2 h.le)]

private theorem bessel_dir (α : ℝ) (p : P) :
    inner ℝ (dir α) p ^ 2 + inner ℝ (dir (α + Real.pi / 2)) p ^ 2 = ‖p‖ ^ 2 := by
  rw [inner_coord, inner_coord, norm_sq_coord]
  simp only [dir, pt_zero, pt_one, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  linear_combination (p 0 ^ 2 + p 1 ^ 2) * Real.sin_sq_add_cos_sq α

/-- [Kranakis2026Segment] Lemma 4.5 (p. 18): for `k ≥ 4` robots that know `d`, some target at
distance `d` is first detected at time `d / cos (π / k)` or later, even when the segment of every
two robots is monitored. -/
theorem known_lower_of_four_le {k : ℕ} (hk : 4 ≤ k) {d : ℝ} (hd : 0 < d) (T : Team k)
    (hT : ∀ x : P, ‖x‖ = d → Detects .all T x) :
    ∃ x : P, ‖x‖ = d ∧ d / Real.cos (Real.pi / k) ≤ detTime .all T x := by
  have hk4 : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hb : 0 < Real.pi / k := div_pos Real.pi_pos (by linarith)
  have hb' : Real.pi / k ≤ Real.pi / 4 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hk4
  have hπ := Real.pi_pos
  by_contra hcon
  push Not at hcon
  obtain ⟨θ, hθ⟩ := empty_cone hk fun i => (T i).pos (d / Real.cos (Real.pi / k))
  set b := Real.pi / k
  have hc : 0 < Real.cos b := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hσ : 0 ≤ Real.sin b := Real.sin_nonneg_of_nonneg_of_le_pi hb.le (by linarith)
  have hσc : Real.sin b ≤ Real.cos b := by
    rw [← Real.sin_pi_div_two_sub]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  set t := d / Real.cos b with htdef
  have hct : Real.cos b * t = d := by rw [htdef]; field_simp
  have hx : ‖d • dir θ‖ = d := by rw [norm_smul, norm_dir, mul_one, Real.norm_of_nonneg hd.le]
  have hτ := (detTime_isLeast (hT _ hx)).1
  obtain ⟨i, s, hs, hcontact⟩ := contact_of_seenAt hd (norm_dir θ) hτ.1 hτ.2
  have hst : s < t := hs.2.trans_lt (hcon _ hx)
  have hp : ‖(T i).pos s‖ ^ 2 ≤ s ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_pos_le' (T i) hs.1) 2
  have hmove (α : ℝ) (h : 0 ≤ inner ℝ (dir α) ((T i).pos t)) :
      -inner ℝ (dir α) ((T i).pos s) ≤ t - s := by
    have := inner_le_of_unit (norm_dir α) (norm_sub_le' (T i) hst.le)
    rw [inner_sub_right] at this
    linarith
  rcases hθ i with h | h
  · have hB := hmove _ h
    have hAB := (bessel_dir (θ + b) ((T i).pos s)).trans_le hp
    have := cone_estimate hc hσ hσc hs.1 hst hAB hB
    have e : inner ℝ (dir θ) ((T i).pos s) =
        Real.cos b * inner ℝ (dir (θ + b)) ((T i).pos s) -
          Real.sin b * inner ℝ (dir (θ + b + Real.pi / 2)) ((T i).pos s) := by
      have h1 : Real.cos θ = Real.cos (θ + b - b) := by ring_nf
      have h2 : Real.sin θ = Real.sin (θ + b - b) := by ring_nf
      simp only [inner_coord, dir, pt_zero, pt_one, Real.cos_add_pi_div_two,
        Real.sin_add_pi_div_two]
      rw [h1, h2, Real.cos_sub, Real.sin_sub]; ring
    rw [hcontact] at e
    linarith
  · have hB := hmove _ h
    have e' : inner ℝ (dir (θ - b - Real.pi / 2)) ((T i).pos s) =
        -inner ℝ (dir (θ - b + Real.pi / 2)) ((T i).pos s) := by
      simp only [inner_coord, dir, pt_zero, pt_one, Real.cos_add_pi_div_two,
        Real.sin_add_pi_div_two, Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two]
      ring
    have hAB : inner ℝ (dir (θ - b)) ((T i).pos s) ^ 2 +
        inner ℝ (dir (θ - b - Real.pi / 2)) ((T i).pos s) ^ 2 ≤ s ^ 2 := by
      rw [e', neg_sq]; exact (bessel_dir (θ - b) ((T i).pos s)).trans_le hp
    have := cone_estimate hc hσ hσc hs.1 hst hAB hB
    have e : inner ℝ (dir θ) ((T i).pos s) =
        Real.cos b * inner ℝ (dir (θ - b)) ((T i).pos s) -
          Real.sin b * inner ℝ (dir (θ - b - Real.pi / 2)) ((T i).pos s) := by
      have h1 : Real.cos θ = Real.cos (θ - b + b) := by ring_nf
      have h2 : Real.sin θ = Real.sin (θ - b + b) := by ring_nf
      rw [e']
      simp only [inner_coord, dir, pt_zero, pt_one, Real.cos_add_pi_div_two,
        Real.sin_add_pi_div_two]
      rw [h1, h2, Real.cos_add, Real.sin_add]; ring
    rw [hcontact] at e
    linarith

/-- The unit vectors `u` whose tangent line `⟨u, ·⟩ = d` the robot touches during `[0, t]`. -/
def touched (p : Traj) (d t : ℝ) : Set P :=
  {u | ∃ s ∈ Icc (0 : ℝ) t, inner ℝ u (p.pos s) = d}

private theorem isClosed_touched (p : Traj) (d t : ℝ) : IsClosed (touched p d t) := by
  let : CompactSpace (Icc (0 : ℝ) t) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hf : Continuous fun z : P × Icc (0 : ℝ) t => inner ℝ z.1 (p.pos z.2) :=
    continuous_fst.inner (p.lip.continuous.comp (continuous_subtype_val.comp continuous_snd))
  have hproj := isClosedMap_fst_of_compactSpace _ (isClosed_eq hf (continuous_const (y := d)))
  convert hproj using 1
  ext u
  constructor
  · rintro ⟨s, hs, h⟩
    exact ⟨(u, ⟨s, hs⟩), h, rfl⟩
  · rintro ⟨⟨v, s⟩, h, rfl⟩
    exact ⟨s, s.property, h⟩

/-- Every unit vector belongs to a triple of unit vectors pairwise at angle `2π/3`. -/
private theorem triple {x : P} (hx : ‖x‖ = 1) :
    ∃ y z : P, ‖y‖ = 1 ∧ ‖z‖ = 1 ∧ inner ℝ x y = -1 / 2 ∧ inner ℝ x z = -1 / 2 ∧
      inner ℝ y z = -1 / 2 := by
  have h3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have h1 : x 0 ^ 2 + x 1 ^ 2 = 1 := by rw [← norm_sq_coord, hx, one_pow]
  refine ⟨pt (-1 / 2 * x 0 - √3 / 2 * x 1) (√3 / 2 * x 0 - 1 / 2 * x 1),
    pt (-1 / 2 * x 0 + √3 / 2 * x 1) (-√3 / 2 * x 0 - 1 / 2 * x 1), ?_, ?_, ?_, ?_, ?_⟩
  · rw [norm_pt, Real.sqrt_eq_one]
    linear_combination h1 + (x 0 ^ 2 + x 1 ^ 2) / 4 * h3
  · rw [norm_pt, Real.sqrt_eq_one]
    linear_combination h1 + (x 0 ^ 2 + x 1 ^ 2) / 4 * h3
  · rw [inner_coord]; simp only [pt_zero, pt_one]
    linear_combination (-1 / 2) * h1
  · rw [inner_coord]; simp only [pt_zero, pt_one]
    linear_combination (-1 / 2) * h1
  · rw [inner_coord]; simp only [pt_zero, pt_one]
    linear_combination (-1 / 2) * h1 - (x 0 ^ 2 + x 1 ^ 2) / 4 * h3

/-- [Dobrev2020Shoreline] Lemma 2 (p. 84): if three robots together touch every tangent by time
`t`, one robot touches two tangents whose normals are at angle `2π/3`. -/
theorem two_contacts (p : Fin 3 → Traj) {d t : ℝ}
    (h : ∀ u : P, ‖u‖ = 1 → ∃ i, u ∈ touched (p i) d t) :
    ∃ i, ∃ x ∈ touched (p i) d t, ∃ y ∈ touched (p i) d t,
      ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ inner ℝ x y = -1 / 2 := by
  by_cases hd : ∃ x : P, ‖x‖ = 1 ∧ ∃ i j, i ≠ j ∧ x ∈ touched (p i) d t ∧ x ∈ touched (p j) d t
  · obtain ⟨x, hx, i, j, hij, hi, hj⟩ := hd
    obtain ⟨y, z, hy, hz, hxy, hxz, hyz⟩ := triple hx
    obtain ⟨m, hm⟩ := h y hy
    obtain ⟨n, hn⟩ := h z hz
    by_cases h1 : m = i
    · subst h1; exact ⟨m, x, hi, y, hm, hx, hy, hxy⟩
    by_cases h2 : m = j
    · subst h2; exact ⟨m, x, hj, y, hm, hx, hy, hxy⟩
    by_cases h3 : n = i
    · subst h3; exact ⟨n, x, hi, z, hn, hx, hz, hxz⟩
    by_cases h4 : n = j
    · subst h4; exact ⟨n, x, hj, z, hn, hx, hz, hxz⟩
    have : m = n := 
      (by decide : ∀ i j m n : Fin 3, i ≠ j → ¬m = i → ¬m = j → ¬n = i → ¬n = j → m = n)
        i j m n hij h1 h2 h3 h4
    subst this
    exact ⟨m, y, hm, z, hn, hy, hz, hyz⟩
  · have hdis : ∀ x : P, ‖x‖ = 1 → ∀ i j, i ≠ j → x ∈ touched (p i) d t →
        x ∉ touched (p j) d t := fun x hx i j hij hi hj => hd ⟨x, hx, i, j, hij, hi, hj⟩
    have hconn : IsPreconnected (Metric.sphere (0 : P) 1) :=
      isPreconnected_sphere (Module.lt_rank_of_lt_finrank (by simp)) 0 1
    rw [isPreconnected_iff_subset_of_disjoint_closed] at hconn
    have hcl i := isClosed_touched (p i) d t
    have hall : ∃ i, Metric.sphere (0 : P) 1 ⊆ touched (p i) d t := by
      rcases hconn _ _ (hcl 0) ((hcl 1).union (hcl 2))
        (fun x hx => by
          obtain ⟨i, hi⟩ := h x (by simpa using hx)
          fin_cases i
          · exact Or.inl hi
          · exact Or.inr (Or.inl hi)
          · exact Or.inr (Or.inr hi))
        (by
          ext x
          simp only [mem_inter_iff, mem_union, mem_empty_iff_false, iff_false]
          rintro ⟨hx, h0, h1 | h1⟩
          · exact hdis x (by simpa using hx) 0 1 (by decide) h0 h1
          · exact hdis x (by simpa using hx) 0 2 (by decide) h0 h1) with h0 | h12
      · exact ⟨0, h0⟩
      · rcases hconn _ _ (hcl 1) (hcl 2) h12
          (by
            ext x
            simp only [mem_inter_iff, mem_empty_iff_false, iff_false]
            rintro ⟨hx, h1, h2⟩
            exact hdis x (by simpa using hx) 1 2 (by decide) h1 h2) with h1 | h2
        · exact ⟨1, h1⟩
        · exact ⟨2, h2⟩
    obtain ⟨i, hi⟩ := hall
    obtain ⟨y, _, hy, _, hxy, _, _⟩ := triple (norm_dir 0)
    exact ⟨i, dir 0, hi (by simp [norm_dir]), y, hi (by simpa using hy), norm_dir 0, hy, hxy⟩

/-- A robot that touches the tangents of two unit vectors at angle `2π/3` needs time `2 d`. -/
private theorem two_mul_le (p : Traj) {x y : P} {d s₁ s₂ : ℝ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hxy : inner ℝ x y = -1 / 2) (h0 : 0 ≤ s₁) (h : s₁ ≤ s₂)
    (h1 : inner ℝ x (p.pos s₁) = d) (h2 : inner ℝ y (p.pos s₂) = d) : 2 * d ≤ s₂ := by
  have hsum : ‖x + y‖ = 1 := by
    have : ‖x + y‖ ^ 2 = 1 := by rw [norm_add_sq_real, hx, hy, hxy]; norm_num
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
  have a := inner_le_of_unit hsum (norm_pos_le' p h0)
  have b := inner_le_of_unit hy (norm_sub_le' p h)
  rw [inner_add_left] at a
  rw [inner_sub_right] at b
  linarith

/-- [Dobrev2020Shoreline] Theorem 1 (p. 84), at known distance `d`: three robots that together
touch every line at distance `d` from the origin by time `t` need `t ≥ 2 d`. -/
theorem shoreline_three (p : Fin 3 → Traj) {d t : ℝ}
    (h : ∀ u : P, ‖u‖ = 1 → ∃ i, ∃ s ∈ Icc (0 : ℝ) t, inner ℝ u ((p i).pos s) = d) :
    2 * d ≤ t := by
  obtain ⟨i, x, ⟨s₁, hs₁, h1⟩, y, ⟨s₂, hs₂, h2⟩, hx, hy, hxy⟩ := two_contacts p h
  rcases le_total s₁ s₂ with hs | hs
  · exact (two_mul_le (p i) hx hy hxy hs₁.1 hs h1 h2).trans hs₂.2
  · exact (two_mul_le (p i) hy hx (by rw [real_inner_comm]; exact hxy) hs₂.1 hs h2 h1).trans hs₁.2

/-- [Kranakis2026Segment] Theorem 4.1 (p. 16), lower bound for three robots that know `d`, from
Lemma 4.4 and [Dobrev2020Shoreline] Theorem 1 (p. 84): no `t < 2 d` bounds every first detection
time on the circle of radius `d`. -/
theorem known_lower_three {d : ℝ} (hd : 0 < d) (T : Team 3)
    (hT : ∀ x : P, ‖x‖ = d → Detects .all T x) {t : ℝ} (ht : t < 2 * d) :
    ∃ x : P, ‖x‖ = d ∧ t < detTime .all T x := by
  by_contra hcon
  push Not at hcon
  refine absurd (shoreline_three T (d := d) (t := t) fun u hu => ?_) (not_le.2 ht)
  have hx : ‖d • u‖ = d := by rw [norm_smul, hu, mul_one, Real.norm_of_nonneg hd.le]
  have hτ := (detTime_isLeast (hT _ hx)).1
  obtain ⟨i, s, hs, h⟩ := contact_of_seenAt hd hu hτ.1 hτ.2
  exact ⟨i, s, ⟨hs.1, hs.2.trans (hcon _ hx)⟩, h⟩

end
end MobilityMatters.Assemble.SegmentSearch

namespace Claims.segment_search
open MobilityMatters.Assemble.SegmentSearch

/-- [Kranakis2026Segment] Theorem 4.1 (p. 16), lower bound at known distance, for every `k ≥ 3`:
Lemma 4.5 (p. 18) for `k ≥ 4` and [Dobrev2020Shoreline] Theorem 1 (p. 84) for `k = 3`. -/
theorem obligation_lb_Kranakis2026Segment_any_known_0_discharged :
    obligation_lb_Kranakis2026Segment_any_known_0_at_model := by
  intro k hk d hd M T hsol ε hε
  have hT : ∀ x : P, ‖x‖ = d → Detects .all T x := fun x hx => hsol ⟨x, hx⟩
  rcases hk.eq_or_lt with rfl | hk4
  · obtain ⟨x, hx, h⟩ := known_lower_three hd T hT (t := (2 - ε) * d) (by nlinarith)
    refine ⟨⟨x, hx⟩, ?_⟩
    change 1 / Real.cos (Real.pi / ((3 : ℕ) : ℝ)) - ε ≤ detTime .all T x / d
    rw [le_div_iff₀ hd, Nat.cast_ofNat, Real.cos_pi_div_three]
    norm_num
    exact h.le
  · obtain ⟨x, hx, h⟩ := known_lower_of_four_le hk4 hd T hT
    refine ⟨⟨x, hx⟩, ?_⟩
    change 1 / Real.cos (Real.pi / (k : ℝ)) - ε ≤ detTime .all T x / d
    have : 1 / Real.cos (Real.pi / (k : ℝ)) ≤ detTime .all T x / d := by
      rw [le_div_iff₀ hd, one_div_mul_eq_div]; exact h
    linarith

/-- [Kranakis2026Segment] Theorem 4.1 (p. 16), lower bound at unknown distance, for every
`k ≥ 3`: a team for all nonzero targets also solves the unit circle, at the same cost. -/
theorem obligation_lb_Kranakis2026Segment_any_unknown_0_discharged :
    obligation_lb_Kranakis2026Segment_any_unknown_0_at_model := by
  intro k hk M T hsol ε hε
  have hne : ∀ x : P, ‖x‖ = 1 → x ≠ 0 := by
    rintro x hx rfl
    simp at hx
  obtain ⟨⟨x, hx⟩, h⟩ := obligation_lb_Kranakis2026Segment_any_known_0_discharged k hk 1 one_pos T
    (fun x => hsol ⟨x.val, hne x.val x.property⟩) ε hε
  refine ⟨⟨x, hne x hx⟩, ?_⟩
  change _ ≤ detTime .all T x / ‖x‖
  rw [hx]
  exact h

end Claims.segment_search
