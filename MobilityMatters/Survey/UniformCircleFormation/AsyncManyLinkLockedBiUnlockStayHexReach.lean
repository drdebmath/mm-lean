module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkLockedClasses
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers03

@[expose] public section

/-!
# The point of `ℓ'` on the side of `a` lies in the sector of `a`

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.3.12 p. 69 (the `n = 6` alternative of
the Bi-aperiodic locked case: the walker next to the non-movable pair reaches its target on `ℓ'`),
with the definition of reachability (§4.1). Subtask of #1081.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.12 p. 69 (the point of `ℓ'` on `a`'s side is reachable by `a`) | `mllbs_perp_reachable` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- The clockwise angle from `T` to itself about `c` is `0`: the difference of the two arguments is `0`, which is the left endpoint of the `toIcoMod` interval. -/
theorem mpr_self (c T : P) : cw c T T = 0 := by
  show toIcoMod Real.two_pi_pos 0 (argAt c T - argAt c T) = 0
  rw [sub_self]
  exact toIcoMod_apply_left _ _

/-- The clockwise angle from `x` to `cwNext S x` about the centre of `S` is no larger than the clockwise angle from `x` to any other point `e` of `S` (`e ∈ S.erase x`, so `e ≠ x`): `cwNext S x` is a clockwise-nearest other point of `S`. -/
theorem mpr_next_le {S : Finset P} {x e : P} (he : e ∈ S.erase x) :
    cw (center S) x (cwNext S x) ≤ cw (center S) x e := by
  unfold cwNext
  split_ifs with h
  · exact (Classical.choose_spec
      (Finset.exists_min_image (S.erase x) (cw (center S) x) h)).2 e he
  · exact absurd ⟨e, he⟩ h

/-- With `T` and `x` both at distance `r` from `c` (`0 < r`) and `T - c` perpendicular to `v` (`dot v (T - c) = 0`), the cosine and sine of the clockwise angle `cw c T x` from `T` to `x` about `c` are expressed through `v` and the two radius vectors: `r ^ 2 * dot v v * cos (cw c T x) = cross v (T - c) * cross v (x - c)` and `r ^ 2 * dot v v * sin (cw c T x) = cross v (T - c) * dot v (x - c)`. -/
theorem mpr_trig {c T x v : P} {r : ℝ} (hr : 0 < r) (hT : ‖T - c‖ = r) (hx : ‖x - c‖ = r)
    (hT0 : dot v (T - c) = 0) :
    r ^ 2 * dot v v * Real.cos (cw c T x) = cross v (T - c) * cross v (x - c) ∧
      r ^ 2 * dot v v * Real.sin (cw c T x) = cross v (T - c) * dot v (x - c) := by
  have hTc : T ≠ c := fun h => by rw [h, sub_self, norm_zero] at hT; linarith
  have hxc : x ≠ c := fun h => by rw [h, sub_self, norm_zero] at hx; linarith
  obtain ⟨hT1, hT2⟩ := lcl_polar hTc
  obtain ⟨hx1, hx2⟩ := lcl_polar hxc
  rw [hT] at hT1 hT2
  rw [hx] at hx1 hx2
  obtain ⟨k, hk⟩ := lcl_cw_eq c T x
  rw [hk, Real.cos_sub_int_mul_two_pi, Real.sin_sub_int_mul_two_pi, Real.cos_sub, Real.sin_sub]
  have e1 : r ^ 2 * (Real.cos (argAt c T) * Real.cos (argAt c x) +
      Real.sin (argAt c T) * Real.sin (argAt c x)) =
      (T - c).ofLp 0 * (x - c).ofLp 0 + (T - c).ofLp 1 * (x - c).ofLp 1 := by
    rw [hT1, hT2, hx1, hx2]; ring
  have e2 : r ^ 2 * (Real.sin (argAt c T) * Real.cos (argAt c x) -
      Real.cos (argAt c T) * Real.sin (argAt c x)) =
      (T - c).ofLp 1 * (x - c).ofLp 0 - (T - c).ofLp 0 * (x - c).ofLp 1 := by
    rw [hT1, hT2, hx1, hx2]; ring
  simp only [dot, cross] at hT0 ⊢
  constructor
  · linear_combination (v.ofLp 0 * v.ofLp 0 + v.ofLp 1 * v.ofLp 1) * e1 +
      (v.ofLp 0 * (x - c).ofLp 0 + v.ofLp 1 * (x - c).ofLp 1) * hT0
  · linear_combination (v.ofLp 0 * v.ofLp 0 + v.ofLp 1 * v.ofLp 1) * e2 -
      (v.ofLp 0 * (x - c).ofLp 1 - v.ofLp 1 * (x - c).ofLp 0) * hT0

/-- Reflection `reflect c v x` of `x` across the line through `c` in direction `v` (with `v` non-zero, `dot v v ≠ 0`) preserves the `dot v`-component of the radius vector and reverses the `cross v`-component: `dot v (reflect c v x - c) = dot v (x - c)` and `cross v (reflect c v x - c) = -cross v (x - c)`. -/
theorem mpr_refl (c v x : P) (hs : dot v v ≠ 0) :
    dot v (reflect c v x - c) = dot v (x - c) ∧
      cross v (reflect c v x - c) = -cross v (x - c) := by
  have e : reflect c v x - c = (2 * dot (x - c) v / dot v v) • v - (x - c) := by
    simp only [reflect]; abel
  rw [e]
  have hd : dot (x - c) v = dot v (x - c) := by simp only [dot]; ring
  simp only [dot, cross, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hs hd ⊢
  constructor
  · have hs' : v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 ≠ 0 := by rw [pow_two, pow_two]; exact hs
    field_simp
    ring
  · ring

/-- For `φ` with `0 ≤ φ < 2 * Real.pi`, a positive sine (`0 < Real.sin φ`) forces `φ < Real.pi`: in the second half of the period the sine is non-positive. -/
theorem mpr_sin_lt {φ : ℝ} (_h0 : 0 ≤ φ) (h1 : φ < 2 * Real.pi) (hs : 0 < Real.sin φ) :
    φ < Real.pi := by
  by_contra h
  have := Real.sin_nonneg_of_nonneg_of_le_pi (x := φ - Real.pi) (by linarith) (by linarith)
  rw [Real.sin_sub_pi] at this
  linarith

/-- For `φ` with `0 ≤ φ`, a negative sine (`Real.sin φ < 0`) forces `Real.pi < φ`: the sine is non-negative on `[0, Real.pi]`. -/
theorem mpr_sin_gt {φ : ℝ} (h0 : 0 ≤ φ) (hs : Real.sin φ < 0) : Real.pi < φ := by
  by_contra h
  have := Real.sin_nonneg_of_nonneg_of_le_pi h0 (not_lt.1 h)
  linarith

/-- Sign propagation through `σ * (M * s) = K ^ 2 * u` with `0 < M` and `K ≠ 0` (so `K ^ 2 > 0`): the signs of `σ` and `u` determine the sign of `s` — positive `σ` and `u` give `0 < s`; positive `σ` and negative `u` give `s < 0`; negative `σ` and positive `u` give `s < 0`; and negative `σ` and negative `u` give `0 < s`. -/
theorem mpr_sgn {σ M s K u : ℝ} (hM : 0 < M) (hK : K ≠ 0) (h : σ * (M * s) = K ^ 2 * u) :
    (0 < σ → 0 < u → 0 < s) ∧ (0 < σ → u < 0 → s < 0) ∧
      (σ < 0 → 0 < u → s < 0) ∧ (σ < 0 → u < 0 → 0 < s) := by
  have hK2 : 0 < K ^ 2 := by positivity
  refine ⟨fun hσ hu => ?_, fun hσ hu => ?_, fun hσ hu => ?_, fun hσ hu => ?_⟩
  · by_contra hs; push Not at hs
    nlinarith [mul_pos hσ hM, mul_pos hK2 hu]
  · by_contra hs; push Not at hs
    nlinarith [mul_pos hσ hM, mul_neg_of_pos_of_neg hK2 hu]
  · by_contra hs; push Not at hs
    nlinarith [mul_neg_of_neg_of_pos hσ hM, mul_pos hK2 hu]
  · by_contra hs; push Not at hs
    nlinarith [mul_neg_of_neg_of_pos hσ hM, mul_neg_of_pos_of_neg hK2 hu]

/-- For `φ` with `0 ≤ φ`, `Real.sin φ ≠ 0` forces `0 < φ`: `φ = 0` would give `Real.sin φ = 0`. -/
theorem mpr_ne_zero {φ : ℝ} (h0 : 0 ≤ φ) (hs : Real.sin φ ≠ 0) : 0 < φ :=
  lt_of_le_of_ne h0 (fun h => hs (by rw [← h, Real.sin_zero]))

/-- If `q`, `a` are consecutive points of a Valid set on its `SEC` with an axis `v` and no point
on it, every point but `q` and its mirror image lies strictly on one side of the perpendicular `ℓ'`
to the axis at the centre and `q` on the other closed side, then the point `T` of the circle on
`ℓ'` on the side of `a` (same sign of `cross v`) lies in the sector of `a`. -/
theorem mllbs_perp_reachable {S : Finset P} (hS : IsValid S) (hsec : ∀ x ∈ S, OnSEC S x)
    {v : P} (hax : IsAxis S v) (hoff : ∀ x ∈ S, reflect (center S) v x ≠ x) {t : ℝ}
    {q a T : P} (hq : q ∈ S) (ha : a ∈ S) (hqa : Consecutive S q a)
    (hap : a ≠ reflect (center S) v q)
    (hpos : ∀ x ∈ S, x ≠ q → x ≠ reflect (center S) v q → 0 < t * dot v (x - center S))
    (hneg : t * dot v (q - center S) ≤ 0) (hT : dist T (center S) = radius S)
    (hT0 : dot v (T - center S) = 0)
    (hTs : 0 < cross v (a - center S) * cross v (T - center S)) :
    Reachable S a T := by
  have hr : 0 < radius S := ft_radius_pos hS
  have hvv : 0 < dot v v := by rw [← mlg_norm_sq]; exact pow_pos (norm_pos_iff.2 hax.1) 2
  have hmem : ∀ x ∈ S, reflect (center S) v x ∈ S := fun x hx => by
    have := Finset.mem_image_of_mem (reflect (center S) v) hx
    rwa [hax.2] at this
  have hn : ∀ x ∈ S, ‖x - center S‖ = radius S := fun x hx => by
    rw [← dist_eq_norm]; exact hsec x hx
  have hTn : ‖T - center S‖ = radius S := by rw [← dist_eq_norm]; exact hT
  have hM : 0 < radius S ^ 2 * dot v v := by positivity
  have haq : a ≠ q := fun h => hqa.1 h.symm
  have hta : 0 < t * dot v (a - center S) := hpos a ha haq hap
  have ht : t ≠ 0 := by rintro rfl; simp at hta
  have hK : cross v (T - center S) ≠ 0 := by
    intro h; rw [h, mul_zero] at hTs; exact lt_irrefl _ hTs
  have hrefl := fun x => mpr_refl (center S) v x hvv.ne'
  -- `q` is strictly off `ℓ'`
  have hq' : t * dot v (q - center S) < 0 := by
    rcases lt_or_eq_of_le hneg with h | h
    · exact h
    exfalso
    apply hS.2.2.1
    have hcr : ∀ y : P, cross (!₂[-(t * v.ofLp 1), t * v.ofLp 0]) y = -(t * dot v y) := by
      intro y; simp [cross, dot]; ring
    refine ⟨!₂[-(t * v.ofLp 1), t * v.ofLp 0], ?_, ?_⟩
    · intro h0
      have := hcr (a - center S)
      have h00 : cross 0 (a - center S) = 0 := by simp [cross]
      rw [h0, h00] at this
      linarith
    · intro x hx
      rw [hcr]
      by_cases hxq : x = q
      · subst hxq; linarith
      by_cases hxr : x = reflect (center S) v q
      · subst hxr; rw [(hrefl q).1]; linarith
      linarith [hpos x hx hxq hxr]
  have hkey : ∀ x ∈ S, (t * cross v (T - center S)) *
      (radius S ^ 2 * dot v v * Real.sin (cw (center S) T x)) =
      cross v (T - center S) ^ 2 * (t * dot v (x - center S)) := fun x hx => by
    rw [(mpr_trig hr hTn (hn x hx) hT0).2]; ring
  have hsg := fun x hx => mpr_sgn hM hK (hkey x hx)
  have hcos : ∀ x ∈ S, radius S ^ 2 * dot v v * Real.cos (cw (center S) T x) =
      cross v (T - center S) * cross v (x - center S) := fun x hx =>
    (mpr_trig hr hTn (hn x hx) hT0).1
  have hrg := fun x => ucf_cw_mem (center S) T x
  have hra := hmem a ha
  have hrq := hmem q hq
  have hca : 0 < Real.cos (cw (center S) T a) := by
    have := hcos a ha
    by_contra h; push Not at h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hM.le h]
  have hcra : Real.cos (cw (center S) T (reflect (center S) v a)) =
      -Real.cos (cw (center S) T a) := by
    have h1 := hcos _ hra
    have h2 := hcos a ha
    rw [(hrefl a).2] at h1
    have : radius S ^ 2 * dot v v * (Real.cos (cw (center S) T (reflect (center S) v a)) +
        Real.cos (cw (center S) T a)) = 0 := by linear_combination h1 + h2
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hM.ne'
    · linarith
  have htq_r : t * dot v (reflect (center S) v q - center S) < 0 := by rw [(hrefl q).1]; exact hq'
  have hta_r : 0 < t * dot v (reflect (center S) v a - center S) := by rw [(hrefl a).1]; exact hta
  have hmemq : ∀ x ∈ S, x ≠ q → x ∈ S.erase q := fun x hx h => Finset.mem_erase.2 ⟨h, hx⟩
  have hmema : ∀ x ∈ S, x ≠ a → x ∈ S.erase a := fun x hx h => Finset.mem_erase.2 ⟨h, hx⟩
  have hcwT := fun x y => ucf_cw_trans (center S) T x y
  rcases lt_or_gt_of_ne (mul_ne_zero ht hK) with hσ | hσ
  · -- `t * cross v (T - c) < 0`: `a` lies clockwise-last of its side; first disjunct
    have sa := (hsg a ha).2.2.1 hσ hta
    have sq := (hsg q hq).2.2.2 hσ hq'
    have srq := (hsg _ hrq).2.2.2 hσ htq_r
    have sra := (hsg _ hra).2.2.1 hσ hta_r
    have pa := mpr_sin_gt (hrg a).1 sa
    have pra := mpr_sin_gt (hrg _).1 sra
    have pq := mpr_sin_lt (hrg q).1 (hrg q).2 sq
    have prq := mpr_sin_lt (hrg _).1 (hrg _).2 srq
    have pq0 := mpr_ne_zero (hrg q).1 sq.ne'
    have prq0 := mpr_ne_zero (hrg _).1 srq.ne'
    have hraa : cw (center S) T (reflect (center S) v a) < cw (center S) T a := by
      by_contra h; push Not at h
      have := Real.cos_le_cos_of_nonneg_of_le_pi
        (x := 2 * Real.pi - cw (center S) T (reflect (center S) v a))
        (y := 2 * Real.pi - cw (center S) T a) (by linarith [(hrg (reflect (center S) v a)).2])
        (by linarith) (by linarith)
      rw [Real.cos_two_pi_sub, Real.cos_two_pi_sub] at this
      linarith
    have hraq : reflect (center S) v a ≠ q := fun h => by rw [h] at sra; linarith
    have hall : ∀ e ∈ S.erase a, cw (center S) T e < cw (center S) T a ∧
        0 < cw (center S) T e := by
      intro e he
      have hea := Finset.ne_of_mem_erase he
      have heS := Finset.mem_of_mem_erase he
      by_cases heq : e = q
      · subst heq; exact ⟨by linarith, pq0⟩
      by_cases her : e = reflect (center S) v q
      · subst her; exact ⟨by linarith, prq0⟩
      have se := (hsg e heS).2.2.1 hσ (hpos e heS heq her)
      have pe := mpr_sin_gt (hrg e).1 se
      refine ⟨?_, by linarith [Real.pi_pos]⟩
      by_contra hle; push Not at hle
      have hlt : cw (center S) T a < cw (center S) T e := lt_of_le_of_ne hle
        (fun h => hea (mlg_eq_of_cw (by rw [hn e heS, hn a ha]) h).symm)
      rcases hqa.2 with h1 | h1
      · have := mpr_next_le (hmemq _ hra hraq)
        rw [h1, hcwT q a, hcwT q (reflect (center S) v a),
          ucf_tm_nonneg (d := cw (center S) T a - cw (center S) T q) (by linarith)
            (by linarith [(hrg a).2]),
          ucf_tm_nonneg (d := cw (center S) T (reflect (center S) v a) - cw (center S) T q) (by linarith)
            (by linarith [(hrg (reflect (center S) v a)).2])] at this
        linarith
      · have := mpr_next_le (hmema e heS hea)
        rw [h1, hcwT a q, hcwT a e,
          ucf_tm_neg (d := cw (center S) T q - cw (center S) T a) (by linarith [(hrg q).1, (hrg a).2])
            (by linarith),
          ucf_tm_nonneg (d := cw (center S) T e - cw (center S) T a) (by linarith)
            (by linarith [(hrg e).2, (hrg a).1])] at this
        linarith [(hrg e).2, (hrg q).1]
    left
    intro e he
    obtain ⟨h1, h2⟩ := hall e he
    rw [hcwT a T, hcwT a e, mpr_self, zero_sub,
      ucf_tm_neg (d := -cw (center S) T a) (by linarith [(hrg a).2]) (by linarith),
      ucf_tm_neg (d := cw (center S) T e - cw (center S) T a) (by linarith [(hrg a).2, (hrg e).1])
        (by linarith)]
    linarith
  · have sa := (hsg a ha).1 hσ hta
    have sq := (hsg q hq).2.1 hσ hq'
    have srq := (hsg _ hrq).2.1 hσ htq_r
    have sra := (hsg _ hra).1 hσ hta_r
    have pa := mpr_sin_lt (hrg a).1 (hrg a).2 sa
    have pra := mpr_sin_lt (hrg _).1 (hrg _).2 sra
    have pq := mpr_sin_gt (hrg q).1 sq
    have prq := mpr_sin_gt (hrg _).1 srq
    have hraa : cw (center S) T a < cw (center S) T (reflect (center S) v a) := by
      by_contra h; push Not at h
      have := Real.cos_le_cos_of_nonneg_of_le_pi (hrg (reflect (center S) v a)).1 pa.le h
      linarith
    right
    intro e he
    have hea := Finset.ne_of_mem_erase he
    have heS := Finset.mem_of_mem_erase he
    by_cases heq : e = q
    · subst heq; linarith
    by_cases her : e = reflect (center S) v q
    · subst her; linarith
    by_contra hle; push Not at hle
    have hlt : cw (center S) T e < cw (center S) T a := lt_of_le_of_ne hle
      (fun h => hea (mlg_eq_of_cw (by rw [hn e heS, hn a ha]) h))
    rcases hqa.2 with h1 | h1
    · have := mpr_next_le (hmemq e heS heq)
      rw [h1, hcwT q a, hcwT q e,
        ucf_tm_neg (d := cw (center S) T a - cw (center S) T q) (by linarith [(hrg q).2, (hrg a).1])
          (by linarith),
        ucf_tm_neg (d := cw (center S) T e - cw (center S) T q) (by linarith [(hrg q).2, (hrg e).1])
          (by linarith)] at this
      linarith
    · have := mpr_next_le (hmema _ hra (hoff a ha))
      rw [h1, hcwT a q, hcwT a (reflect (center S) v a),
        ucf_tm_nonneg (d := cw (center S) T q - cw (center S) T a) (by linarith)
          (by linarith [(hrg q).2, (hrg a).1]),
        ucf_tm_nonneg (d := cw (center S) T (reflect (center S) v a) - cw (center S) T a) (by linarith)
          (by linarith [(hrg (reflect (center S) v a)).2, (hrg a).1])] at this
      linarith

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
