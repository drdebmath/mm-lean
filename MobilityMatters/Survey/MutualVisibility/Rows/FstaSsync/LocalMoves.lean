module

public import MobilityMatters.Survey.MutualVisibility.Rows.FstaSsync.PairSafety
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
public import MobilityMatters.Survey.MutualVisibility.Shared.DupFrDistTolocal

@[expose] public section

/-!
# The local perpendicular rule exists, is frame independent, survives truncation

Subtask #1909 of hub task #1860.  All four lemmas PROVED (no sorry, standard axioms only).

Local facts about `LocalMove`: existence on finite views, invariance under frames, positive truncation, own point.

| Source | Lean declaration | Status |
| --- | --- | --- |
| Deterministic design for #1860 based on [Bhagat2019Visibility] pp. 4–9 | `exists_localMove` | PROVED |
| same (frames: similarities with reflection, `Plane/Robots.lean`) | `localMove_toGlobal` | PROVED |
| same (non-rigid stops) | `localMove_truncate` | PROVED |
| same | `localMove_insert_self` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.FstaSsync.Solver

open MobilityMatters.Plane
open MobilityMatters.Schedule
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.MutualVisibility.Models

/-! ## Helpers: a frame is a similarity -/

/-- The `0` coordinate of the point `x` in the frame `F`: `F.scale` times the first row of `F.R` applied to `x - F.origin`, i.e. the first component of `scale • R (x - origin)`. -/
theorem lm_toLocal0 (F : Frame) (x : P) : F.toLocal x 0 =
    F.scale * (F.R 0 0 * (x 0 - F.origin 0) + F.R 0 1 * (x 1 - F.origin 1)) := by
  simp [Frame.toLocal]

/-- The `1` coordinate of the point `x` in the frame `F`: `F.scale` times the second row of `F.R` applied to `x - F.origin`, i.e. the second component of `scale • R (x - origin)`. -/
theorem lm_toLocal1 (F : Frame) (x : P) : F.toLocal x 1 =
    F.scale * (F.R 1 0 * (x 0 - F.origin 0) + F.R 1 1 * (x 1 - F.origin 1)) := by
  simp [Frame.toLocal]

/-- The columns of `F.R` are orthonormal, unpacked from `F.orthogonal` (`F.R.transpose * F.R = 1`): the first column has squared length `1`, the two columns are orthogonal, and the second column has squared length `1`. -/
theorem lm_orth (F : Frame) : F.R 0 0 ^ 2 + F.R 1 0 ^ 2 = 1 ∧
    F.R 0 0 * F.R 0 1 + F.R 1 0 * F.R 1 1 = 0 ∧ F.R 0 1 ^ 2 + F.R 1 1 ^ 2 = 1 := by
  have h00 := congrFun (congrFun F.orthogonal 0) 0
  have h01 := congrFun (congrFun F.orthogonal 0) 1
  have h11 := congrFun (congrFun F.orthogonal 1) 1
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.one_apply,
    Fin.isValue, ↓reduceIte, zero_ne_one] at h00 h01 h11
  exact ⟨by linear_combination h00, by linear_combination h01, by linear_combination h11⟩

/-- Passing to the frame `F` multiplies distances by `F.scale`: the distance between `F.toLocal x` and `F.toLocal y` is `F.scale * dist x y`, since `F.R` is orthogonal and the origin cancels in the difference. -/
theorem lm_dist_toLocal (F : Frame) (x y : P) :
    dist (F.toLocal x) (F.toLocal y) = F.scale * dist x y :=
  MobilityMatters.Survey.MutualVisibility.Shared.dup_dist_toLocal F x y

/-- The change of coordinates `F.toLocal` is injective: distinct global points have distinct local coordinates, as `F.toGlobal` is its two-sided inverse. -/
theorem lm_toLocal_injective (F : Frame) : Function.Injective F.toLocal := by
  intro x y h
  have hg := congrArg F.toGlobal h
  simpa only [Frame.toGlobal_toLocal] using hg

/-- The scalar product `moveDot` of the local difference vectors `F.toLocal x - F.toLocal y` and `F.toLocal z - F.toLocal w` is `F.scale ^ 2` times the scalar product of the corresponding global difference vectors; orthogonality of `F.R` preserves the dot product up to the squared scale. -/
theorem lm_moveDot_toLocal (F : Frame) (x y z w : P) :
    moveDot (F.toLocal x - F.toLocal y) (F.toLocal z - F.toLocal w) =
      F.scale ^ 2 * moveDot (x - y) (z - w) := by
  obtain ⟨h00, h01, h11⟩ := lm_orth F
  simp only [moveDot, PiLp.sub_apply, lm_toLocal0, lm_toLocal1]
  linear_combination (F.scale ^ 2 * (x 0 - y 0) * (z 0 - w 0)) * h00 +
    (F.scale ^ 2 * ((x 0 - y 0) * (z 1 - w 1) + (x 1 - y 1) * (z 0 - w 0))) * h01 +
    (F.scale ^ 2 * (x 1 - y 1) * (z 1 - w 1)) * h11

/-- The signed cross product `moveCross` of the local difference vectors `F.toLocal x - F.toLocal y` and `F.toLocal z - F.toLocal w` is `F.scale ^ 2 * (F.R 0 0 * F.R 1 1 - F.R 0 1 * F.R 1 0)` times the cross product of the global difference vectors; the factor is `F.scale ^ 2` times the determinant of `F.R`, so a reflection changes its sign. -/
theorem lm_moveCross_toLocal (F : Frame) (x y z w : P) :
    moveCross (F.toLocal x - F.toLocal y) (F.toLocal z - F.toLocal w) =
      F.scale ^ 2 * (F.R 0 0 * F.R 1 1 - F.R 0 1 * F.R 1 0) * moveCross (x - y) (z - w) := by
  simp only [moveCross, PiLp.sub_apply, lm_toLocal0, lm_toLocal1]
  ring

/-- The determinant of the orthogonal matrix `F.R`, written as `F.R 0 0 * F.R 1 1 - F.R 0 1 * F.R 1 0`, has absolute value `1`: an orthogonal map in dimension two has determinant `1` or `-1`. -/
theorem lm_abs_det (F : Frame) : |F.R 0 0 * F.R 1 1 - F.R 0 1 * F.R 1 0| = 1 := by
  obtain ⟨h00, h01, h11⟩ := lm_orth F
  have h : |F.R 0 0 * F.R 1 1 - F.R 0 1 * F.R 1 0| ^ 2 = 1 := by
    rw [sq_abs]
    linear_combination (F.R 0 1 ^ 2 + F.R 1 1 ^ 2) * h00 + h11 -
      (F.R 0 0 * F.R 0 1 + F.R 1 0 * F.R 1 1) * h01
  have := abs_nonneg (F.R 0 0 * F.R 1 1 - F.R 0 1 * F.R 1 0)
  nlinarith

/-- Under the hypothesis `h : s + t = 1`, the frame `F` sends the affine combination `s • a + t • b` to the same affine combination of the local coordinates, `s • F.toLocal a + t • F.toLocal b`; the condition `s + t = 1` is what makes the translation by `F.origin` cancel. -/
theorem lm_toLocal_comb (F : Frame) (a b : P) (s t : ℝ) (h : s + t = 1) :
    F.toLocal (s • a + t • b) = s • F.toLocal a + t • F.toLocal b := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, lm_toLocal0]
    linear_combination (F.scale * (F.R 0 0 * F.origin 0 + F.R 0 1 * F.origin 1)) * h
  · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, lm_toLocal1]
    linear_combination (F.scale * (F.R 1 0 * F.origin 0 + F.R 1 1 * F.origin 1)) * h

/-- Membership in an open segment is preserved by the frame change `F.toLocal`: `F.toLocal p` lies in the open segment from `F.toLocal a` to `F.toLocal b` if and only if `p` lies in the open segment from `a` to `b`, with the same witnessing coefficients `s` and `t`. -/
theorem lm_mem_openSegment_toLocal (F : Frame) {a b p : P} :
    F.toLocal p ∈ openSegment ℝ (F.toLocal a) (F.toLocal b) ↔ p ∈ openSegment ℝ a b := by
  constructor
  · rintro ⟨s, t, hs, ht, hst, he⟩
    refine ⟨s, t, hs, ht, hst, lm_toLocal_injective F ?_⟩
    rw [lm_toLocal_comb F a b s t hst, he]
  · rintro ⟨s, t, hs, ht, hst, rfl⟩
    exact ⟨s, t, hs, ht, hst, (lm_toLocal_comb F a b s t hst).symm⟩

/-! ## The four lemmas -/

/-- Every finite view admits a rule destination. -/
theorem exists_localMove (V : Set P) (p : P) (hV : V.Finite) : ∃ q, LocalMove V p q := by
  by_cases hc : CanMove V p
  swap
  · refine ⟨p, by simp [hc], fun h => absurd rfl h, fun a _ _ => ?_, fun a _ b _ _ => ?_⟩
    · rw [dist_self]; positivity
    · rw [dist_self, zero_mul]; exact abs_nonneg _
  obtain ⟨a, ha, b, hb, hab, hp⟩ := hc
  set v : P := b - a with hvdef
  set w : P := WithLp.toLp 2 ![-(v 1), v 0] with hwdef
  have hw0 : w 0 = -(v 1) := by simp [w]
  have hw1 : w 1 = v 0 := by simp [w]
  have hv : v ≠ 0 := sub_ne_zero.2 (Ne.symm hab)
  have hw : w ≠ 0 := by
    intro h
    apply hv
    have e0 : w 0 = 0 := by rw [h]; rfl
    have e1 : w 1 = 0 := by rw [h]; rfl
    rw [hw0] at e0
    rw [hw1] at e1
    ext i
    fin_cases i
    · simpa using e1
    · simpa using neg_eq_zero.1 e0
  have hN : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hev1 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ∀ x ∈ V, x ≠ p → ε < dist x p / 32 / ‖w‖ := by
    refine (Filter.eventually_all_finite hV).2 ?_
    intro x _
    by_cases hx : x = p
    · exact Filter.Eventually.of_forall fun _ h => absurd hx h
    · have hd := dist_pos.2 hx
      exact (eventually_nhdsWithin_of_eventually_nhds
        (eventually_lt_nhds (by positivity))).mono fun _ h _ => h
  have hev2 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ∀ y ∈ V ×ˢ V, moveCross (y.1 - p) (y.2 - p) ≠ 0 →
        ε < |moveCross (y.1 - p) (y.2 - p)| / (32 * max (dist y.1 p) (dist y.2 p)) / ‖w‖ := by
    refine (Filter.eventually_all_finite (hV.prod hV)).2 ?_
    intro y _
    by_cases hy : moveCross (y.1 - p) (y.2 - p) = 0
    · exact Filter.Eventually.of_forall fun _ h => absurd hy h
    · have h1 : y.1 ≠ p := by
        intro e
        apply hy
        simp [moveCross, e]
      have hd : 0 < dist y.1 p := dist_pos.2 h1
      have hM : 0 < max (dist y.1 p) (dist y.2 p) := lt_max_of_lt_left hd
      have hc0 : 0 < |moveCross (y.1 - p) (y.2 - p)| := abs_pos.2 hy
      exact (eventually_nhdsWithin_of_eventually_nhds
        (eventually_lt_nhds (by positivity))).mono fun _ h _ => h
  have hpos : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε, ⟨h1, h2⟩, hε⟩ := ((hev1.and hev2).and hpos).exists
  have hsub : p + ε • w - p = ε • w := add_sub_cancel_left _ _
  have hdist : dist (p + ε • w) p = ε * ‖w‖ := by
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hε]
  have hne : p + ε • w ≠ p := by
    intro e
    have h0 : ε • w = 0 := by rw [← hsub, e, sub_self]
    rcases smul_eq_zero.1 h0 with h | h
    · exact hε.ne' h
    · exact hw h
  refine ⟨p + ε • w, ⟨fun _ => ⟨a, ha, b, hb, hab, hp⟩, fun _ => hne⟩, fun _ => ?_,
    fun x hx hxp => ?_, fun x hx y hy hxy => ?_⟩
  · refine ⟨a, ha, b, hb, hab, hp, ?_⟩
    rw [hsub]
    simp only [moveDot, PiLp.smul_apply, smul_eq_mul, hw0, hw1]
    ring
  · rw [hdist]
    have h1' := h1 x hx hxp
    rw [lt_div_iff₀ hN] at h1'
    linarith
  · rw [hdist]
    have hxp : x ≠ p := by
      intro e
      apply hxy
      simp [moveCross, e]
    have hM : 0 < 32 * max (dist x p) (dist y p) := by
      have := dist_pos.2 hxp
      have : 0 < max (dist x p) (dist y p) := lt_max_of_lt_left this
      positivity
    have h2' : ε < |moveCross (x - p) (y - p)| / (32 * max (dist x p) (dist y p)) / ‖w‖ :=
      h2 (x, y) ⟨hx, hy⟩ hxy
    rw [lt_div_iff₀ hN, lt_div_iff₀ hM] at h2'
    exact h2'.le
/-- The rule is frame independent: a rule move in local coordinates (any similarity, reflections
included) is a rule move in global coordinates. -/
theorem localMove_toGlobal {F : Frame} {V : Set P} {p q : P}
    (h : LocalMove (F.toLocal '' V) (F.toLocal p) q) : LocalMove V p (F.toGlobal q) := by
  set g := F.toGlobal q
  have hq : q = F.toLocal g := (F.toLocal_toGlobal q).symm
  rw [hq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hinj := lm_toLocal_injective F
  have hs := F.scale_pos
  have hne : F.toLocal g ≠ F.toLocal p ↔ g ≠ p := hinj.ne_iff
  have hcan : CanMove (F.toLocal '' V) (F.toLocal p) ↔ CanMove V p := by
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, hab, hp⟩
      exact ⟨a, ha, b, hb, fun e => hab (by rw [e]), (lm_mem_openSegment_toLocal F).1 hp⟩
    · rintro ⟨a, ha, b, hb, hab, hp⟩
      exact ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, hinj.ne hab, (lm_mem_openSegment_toLocal F).2 hp⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hne, h1, hcan]
  · intro hgp
    obtain ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, hab, hp, hd⟩ := h2 (hne.2 hgp)
    refine ⟨a, ha, b, hb, fun e => hab (by rw [e]), (lm_mem_openSegment_toLocal F).1 hp, ?_⟩
    rw [lm_moveDot_toLocal] at hd
    exact (mul_eq_zero.1 hd).resolve_left (by positivity)
  · intro a ha hap
    have h3' := h3 _ ⟨a, ha, rfl⟩ (hinj.ne hap)
    rw [lm_dist_toLocal, lm_dist_toLocal, mul_div_assoc] at h3'
    exact le_of_mul_le_mul_left h3' hs
  · intro a ha b hb hc
    have hdet := lm_abs_det F
    have hdet0 : F.R 0 0 * F.R 1 1 - F.R 0 1 * F.R 1 0 ≠ 0 := by
      intro e
      rw [e, abs_zero] at hdet
      exact zero_ne_one hdet
    have hc' := lm_moveCross_toLocal F a p b p
    have h4' := h4 _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      (by rw [hc']; exact mul_ne_zero (mul_ne_zero (by positivity) hdet0) hc)
    rw [hc', abs_mul, abs_mul, hdet, lm_dist_toLocal, lm_dist_toLocal, lm_dist_toLocal,
      ← mul_max_of_nonneg _ _ hs.le, abs_of_pos (by positivity : (0 : ℝ) < F.scale ^ 2)] at h4'
    have key : F.scale ^ 2 * (dist g p * (32 * max (dist a p) (dist b p))) ≤
        F.scale ^ 2 * |moveCross (a - p) (b - p)| := by
      calc F.scale ^ 2 * (dist g p * (32 * max (dist a p) (dist b p)))
          = F.scale * dist g p * (32 * (F.scale * max (dist a p) (dist b p))) := by ring
        _ ≤ F.scale ^ 2 * 1 * |moveCross (a - p) (b - p)| := h4'
        _ = F.scale ^ 2 * |moveCross (a - p) (b - p)| := by ring
    exact le_of_mul_le_mul_left key (by positivity)
/-- Every positive truncation of a rule move is a rule move (non-rigid stops). -/
theorem localMove_truncate {V : Set P} {p q : P} {s : ℝ}
    (h : LocalMove V p q) (hs : 0 < s) (hs' : s ≤ 1) : LocalMove V p (p + s • (q - p)) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hsub : p + s • (q - p) - p = s • (q - p) := add_sub_cancel_left _ _
  have hdist : dist (p + s • (q - p)) p = s * dist q p := by
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hs, dist_eq_norm]
  have hne : p + s • (q - p) ≠ p ↔ q ≠ p := by
    constructor
    · intro h e
      apply h
      rw [e, sub_self, smul_zero, add_zero]
    · intro h e
      apply h
      have h0 : s • (q - p) = 0 := by rw [← hsub, e, sub_self]
      rcases smul_eq_zero.1 h0 with h0 | h0
      · exact absurd h0 hs.ne'
      · exact sub_eq_zero.1 h0
  refine ⟨hne.trans h1, fun hq => ?_, fun a ha hap => ?_, fun a ha b hb hc => ?_⟩
  · obtain ⟨a, ha, b, hb, hab, hp, hd⟩ := h2 (hne.1 hq)
    refine ⟨a, ha, b, hb, hab, hp, ?_⟩
    rw [hsub]
    simp only [moveDot, PiLp.smul_apply, smul_eq_mul] at hd ⊢
    linear_combination s * hd
  · rw [hdist]
    calc s * dist q p ≤ 1 * dist q p := mul_le_mul_of_nonneg_right hs' dist_nonneg
      _ = dist q p := one_mul _
      _ ≤ _ := h3 a ha hap
  · rw [hdist]
    have hm : 0 ≤ dist q p * (32 * max (dist a p) (dist b p)) := by positivity
    calc s * dist q p * (32 * max (dist a p) (dist b p))
        = s * (dist q p * (32 * max (dist a p) (dist b p))) := by ring
      _ ≤ 1 * (dist q p * (32 * max (dist a p) (dist b p))) :=
        mul_le_mul_of_nonneg_right hs' hm
      _ = dist q p * (32 * max (dist a p) (dist b p)) := one_mul _
      _ ≤ _ := h4 a ha b hb hc
/-- Whether the robot's own point is in its view does not matter. -/
theorem localMove_insert_self {V : Set P} {p q : P} :
    LocalMove (insert p V) p q ↔ LocalMove V p q := by
  have hcan : CanMove (insert p V) p ↔ CanMove V p := by
    constructor
    · rintro ⟨a, ha, b, hb, hab, hp⟩
      have hap : a ≠ p := by
        rintro rfl
        exact hab (left_mem_openSegment_iff.1 hp)
      have hbp : b ≠ p := by
        rintro rfl
        exact hab (right_mem_openSegment_iff.1 hp)
      exact ⟨a, ha.resolve_left hap, b, hb.resolve_left hbp, hab, hp⟩
    · rintro ⟨a, ha, b, hb, hab, hp⟩
      exact ⟨a, Or.inr ha, b, Or.inr hb, hab, hp⟩
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1.trans hcan, fun hq => ?_, fun a ha => h3 a (Or.inr ha),
      fun a ha b hb => h4 a (Or.inr ha) b (Or.inr hb)⟩
    obtain ⟨a, ha, b, hb, hab, hp, hd⟩ := h2 hq
    have hap : a ≠ p := by
      rintro rfl
      exact hab (left_mem_openSegment_iff.1 hp)
    have hbp : b ≠ p := by
      rintro rfl
      exact hab (right_mem_openSegment_iff.1 hp)
    exact ⟨a, ha.resolve_left hap, b, hb.resolve_left hbp, hab, hp, hd⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1.trans hcan.symm, fun hq => ?_, fun a ha hap => h3 a (ha.resolve_left hap) hap,
      fun a ha b hb hc => ?_⟩
    · obtain ⟨a, ha, b, hb, hab, hp, hd⟩ := h2 hq
      exact ⟨a, Or.inr ha, b, Or.inr hb, hab, hp, hd⟩
    · have hap : a ≠ p := by
        rintro rfl
        apply hc
        simp [moveCross]
      have hbp : b ≠ p := by
        rintro rfl
        apply hc
        simp [moveCross]
      exact h4 a (ha.resolve_left hap) b (hb.resolve_left hbp) hc

end MobilityMatters.Survey.MutualVisibility.FstaSsync.Solver
